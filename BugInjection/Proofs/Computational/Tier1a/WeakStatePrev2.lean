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
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol3
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.ParseProstBytes1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b
import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1

/-!
# `Historical/WeakState` Full Archived-Session Decode (`WeakStatePrev2`)

Assembles all 11 encoded fields of `encodeSessionStructure old_sd` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`) together with the `+0x20e8 -> +0x25ac -> +0x1f20 -> +0x1f6c`
`5 × 320`-byte `memcpy` bounce and version guard (`msgVer32 = 4#32`) into
`mdp_decode_old_session_at_20f4`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2

open Arm64 AtomSep AtomSep.ObjLink VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Pure
  VerifiedLibraries.MuslRust CryptoGames.LibsignalSession CryptoVerification.LibsignalProtoCodec
  LibsignalBinary.Proofs.Runtime.Spec LibsignalBinary.Proofs.Protocol.DefsLayout
  LibsignalBinary.Proofs.Protocol.DefsSpecsWire LibsignalBinary.Proofs.Cli.ExtDepsProtocol
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol3 LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
  LibsignalBinary.Proofs.Cli.HandshakeBase LibsignalBinary.Proofs.Cli.RatchetEncrypt3
  LibsignalBinary.Proofs.Cli.ParseProstVarint1 LibsignalBinary.Proofs.Cli.ParseProstBytes1
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0 LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1a LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1b
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1
  BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
  BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a
open Arm64.Process (ProcessOutcome)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open LibsignalBinary.Proofs.Protocol.Placement (decodeVarintSlowSym)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (reaches_mat_uninit reaches_forget_ptsTo)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d (reaches_cursor_bd)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2c (
  cst16Off20Val cst16Off20Val_split pack_empty_vec_chain pack_empty_protoChainHdr
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev2 (
  SessionMid304Own reloc_sessionMid304 pack_sessionStructureOwn sessionArchive_field_bounds
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase (
  WeakStatePlacement reaches_with_wsMdp ws_handshake_decode_varint_encode_ok ws_memcpy_uninit_ok
)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b (
  handshake_bytes_merge_fresh_nonempty_ok uninitChunks ptsToUninit_eq_chunks EmptyVecU8
)
open BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1 (handshake_chain_merge_fresh_ok)

attribute [local simp]
  handshakeDecodeVarintEncodeSpec_frameX16 handshakeDecodeVarintEncodeSpec_frameX30
  handshakeBytesMergeFreshSpec_frameX16 handshakeBytesMergeFreshSpec_frameX30
  handshakeChainMergeFreshSpec_frameX16 handshakeChainMergeFreshSpec_frameX30
  rawVecGrowOneSpec_frameX16 rawVecGrowOneSpec_frameX30
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  readSlice_zero_leBytes128_pair word128OfBytesLE_leBytes128_pair_0
  word128OfBytesLE_leBytes128_pair_16
attribute [local irreducible] mallocPhysCost mallocSlotsCost

/-! ## 1. Public Empty-Slot Bundle & Internal Context Helpers -/

/-- Freshly initialized empty `SessionStructure` slots at `spF + 0x930..0xa88` (`344` bytes)
produced by `+0x1ed0..+0x1f40` before jumping to `+0x20f4`. -/
@[expose] def MdpEmptySessionSlotsOwn (spF : BitVec 64) : SepProp :=
  ptsToU64 (spF + 0x930#64) .full 0#64 ∗ ptsToU64 (spF + 0x938#64) .full 1#64 ∗
  ptsToU64 (spF + 0x940#64) .full 0#64 ∗ ptsToU64 (spF + 0x948#64) .full 0#64 ∗
  ptsToU64 (spF + 0x950#64) .full 1#64 ∗ ptsToU64 (spF + 0x958#64) .full 0#64 ∗
  ptsToU64 (spF + 0x960#64) .full 0#64 ∗ ptsToU64 (spF + 0x968#64) .full 1#64 ∗
  ptsToU64 (spF + 0x970#64) .full 0#64 ∗ ptsToU64 (spF + 0x978#64) .full 0#64 ∗
  ptsToU64 (spF + 0x980#64) .full 8#64 ∗ ptsToU64 (spF + 0x988#64) .full 0#64 ∗
  ptsToU64 (spF + 0x990#64) .full 0#64 ∗ ptsToU64 (spF + 0x998#64) .full 1#64 ∗
  ptsToU64 (spF + 0x9a0#64) .full 0#64 ∗ ptsToU64 (spF + 0x9a8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x9b0#64) .full 1#64 ∗ ptsToU64 (spF + 0x9b8#64) .full 0#64 ∗
  ptsToU64 (spF + 0x9c0#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0x9c8#64) 96 ∗
  ptsToU64 (spF + 0xa28#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0xa30#64) 40 ∗
  ptsToU64 (spF + 0xa58#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0xa60#64) 24 ∗
  ptsToU32 (spF + 0xa78#64) .full 0#32 ∗ ptsToU32 (spF + 0xa7c#64) .full 0#32 ∗
  ptsToU32 (spF + 0xa80#64) .full 0#32 ∗ ptsToU32 (spF + 0xa84#64) .full 0#32

private abbrev mdpPc (pl : LinkPlacement) (off : BitVec 64) : BitVec 64 :=
  pl.atomAddr messageDecryptPrekeyClosureAtom.id + off

private abbrev MdpCur (spF : BitVec 64) : BitVec 64 → List (BitVec 8) → SepProp :=
  CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64)

private abbrev EmptyVecU8At (spF off : BitVec 64) : SepProp :=
  ptsToU64 (spF + off) .full 0#64 ∗ ptsToU64 (spF + (off + 8#64)) .full 1#64 ∗
  ptsToU64 (spF + (off + 16#64)) .full 0#64

private structure MdpPrevPoolEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (pops : CliProtocolModelOps) (abortPre : SepProp) where
  (base : MdpPrevEnv (ctx := ctx) m pops)
  (hpool : HandshakeSmallPool onExit pl ctx m)
  (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
  (hrt : RuntimeSatisfiesModule pl)
  (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)

private theorem regs_eq_x1_sp (r : MachineRegs) {v sp0 : BitVec 64}
    (hx1 : r.x1 = v) (hsp : r.sp = sp0) : r = { r with x1 := v, sp := sp0 } := by
  cases r; dsimp at hx1 hsp; subst hx1 hsp; rfl

private theorem pack_mdp_cursor {spF ptr : BitVec 64} {bs : List (BitVec 8)}
    (hbpp : (spF + 0xbe8#64).toNat + 8 ≤ 2 ^ 64)
    (hsl : (spF + 0x920#64).toNat + 16 ≤ 2 ^ 64)
    (hbd : ptr.toNat + bs.length ≤ 2 ^ 64) :
    (ptsToU64 (spF + 0xbe8#64) .full (spF + 0x920#64) ∗
      ptsToU64 (spF + 0x920#64) .full ptr ∗
      ptsToU64 ((spF + 0x920#64) + 8#64) .full (BitVec.ofNat 64 bs.length)) ⊢
    CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64) ptr bs :=
  pure_sepConj_intro_left ⟨hbpp, hsl, hbd⟩ Entails.rfl

private theorem delimited_cursor_split (curPtr : BitVec 64) (dq : Dfrac)
    (tagByte : BitVec 8) (body rest : List (BitVec 8))
    (hlen62 : (tagByte :: (encodeVarint (BitVec.ofNat 64 body.length) ++ (body ++ rest))).length < 2 ^ 62) :
    let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    let seg := encodeDelimited tagByte body
    1 + (vBs.length + body.length) = seg.length ∧
      ptsTo (curPtr + 1#64) dq (vBs ++ (body ++ rest)) =
        (ptsTo (curPtr + 1#64) dq (vBs ++ body) ∗
          ptsTo (curPtr + BitVec.ofNat 64 seg.length) dq rest) ∧
      (ptsTo curPtr dq [tagByte] ∗ ptsTo (curPtr + 1#64) dq (vBs ++ body)) =
        ptsTo curPtr dq seg := by
  intro vBs seg
  have hseg : seg = [tagByte] ++ (vBs ++ body) := by simp [seg, encodeDelimited, vBs]
  have hlen : 1 + (vBs.length + body.length) = seg.length := by rw [hseg]; simp; omega
  have hv_bd : 1 + (vBs.length + body.length) + rest.length < 2 ^ 62 := by
    dsimp only [vBs]; simp [List.length_append] at hlen62; omega
  have hptr2 : (curPtr + 1#64) + BitVec.ofNat 64 (vBs.length + body.length) =
      curPtr + BitVec.ofNat 64 seg.length := by
    rw [← hlen]; exact bv_add_ofNat_assoc curPtr 1 _ (by omega)
  refine ⟨hlen, ?_, ?_⟩
  · rw [← List.append_assoc, ← hptr2, ← List.length_append]
    exact ptsTo_append (by simp only [List.length_append]; omega)
  · rw [hseg]; exact (ptsTo_append (addr := curPtr) (dq := dq) (bs1 := [tagByte])
      (bs2 := vBs ++ body) (by simp only [List.length_singleton, List.length_append]; omega)).symm

/-! ## 2. Unified `u32` (`ver`, `prevCtr`, `remReg`, `locReg`) & `bytes` Field Steps -/

private inductive SsU32Tag | ver | prevCtr | remReg | locReg deriving DecidableEq

private def SsU32Tag.spec : SsU32Tag → MdpTagSpec
  | .ver => { tagByte := 0x08#8, tagVal := 8#64, wireVal := 0#64, idx := 0, targetLocalOff := 0xa8 }
  | .prevCtr => { tagByte := 0x28#8, tagVal := 40#64, wireVal := 0#64, idx := 4, targetLocalOff := 0xd4 }
  | .remReg => { tagByte := 0x50#8, tagVal := 80#64, wireVal := 0#64, idx := 9, targetLocalOff := 0x298 }
  | .locReg => { tagByte := 0x58#8, tagVal := 88#64, wireVal := 0#64, idx := 10, targetLocalOff := 0x280 }

private def SsU32Tag.spOff : SsU32Tag → BitVec 64
  | .ver => 0xa78#64 | .prevCtr => 0xa7c#64 | .remReg => 0xa80#64 | .locReg => 0xa84#64

private def SsU32Tag.tailOff : SsU32Tag → BitVec 64
  | .ver => 0x2408#64 | .remReg => 0x2548#64 | .locReg => 0x2540#64 | .prevCtr => 0#64

private theorem ss_u32_store_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops)
    (tag : SsU32Tag) (val : BitVec 32) (r : MachineRegs) (Frame : SepProp)
    (post : BitVec 64 → SepProp) (hne : tag ≠ .prevCtr)
    (hs : MdpMergeSavedRegs e.rb0 e.a e.prevBuf r) (hx1 : r.x1 = val.zeroExtend 64)
    (hk : ∀ rOut : MachineRegs, MdpMergeSavedRegs e.rb0 e.a e.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ ptsToU32 (e.spF + tag.spOff) .full val ∗ Frame) post) :
    Reaches onExit (mdpPc pl tag.tailOff)
      (ctx ∗ regsOwn r ∗ ptsToU32 (e.spF + tag.spOff) .full 0#32 ∗ Frame) post := by
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  cases tag
  on_goal 2 => exact absurd rfl hne
  on_goal 1 =>
    dsimp only [SsU32Tag.tailOff, SsU32Tag.spOff] at hk ⊢
    refine reaches_with_wsMdp wsMdpWin_2408 0x2408 0 e.hpl.no_veneers e.hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_; have _ := hsub
  on_goal 2 =>
    dsimp only [SsU32Tag.tailOff, SsU32Tag.spOff] at hk ⊢
    refine reaches_with_wsMdp wsMdpWin_2540 0x2540 8 e.hpl.no_veneers e.hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_; have _ := hsub
  on_goal 3 =>
    dsimp only [SsU32Tag.tailOff, SsU32Tag.spOff] at hk ⊢
    refine reaches_with_wsMdp wsMdpWin_2540 0x2540 0 e.hpl.no_veneers e.hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun hsub _ => ?_; have _ := hsub
  all_goals (
    rw [regs_eq_x1_sp r hx1 hs.1]; dsimp only [ptsToU32, MdpPrevEnv.spF]
    sym_steps 2; sym_bind_regs rOut
    refine reaches_exit_sub pl ctx 0x20e8#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
    exact Reaches.mono_pre (by dsimp only [ptsToU32, MdpPrevEnv.spF]; sep_frame)
      (hk rOut (mdpMergeSavedRegs_postCall rOut hs hs)))

private theorem ss_u32_at_jt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops)
    (tag : SsU32Tag) (val : BitVec 32) (curPtr : BitVec 64) (rest : List (BitVec 8))
    (pa sa : Nat) (rJt : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hv0 : val ≠ 0#32)
    (hlen62 : (encodeProto3U32 tag.spec.tagByte val ++ rest).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hsJt : MdpMergeSavedRegs e.rb0 e.a e.prevBuf rJt) (hx0Jt : rJt.x0 = 0#64)
    (hk : ∀ rOut : MachineRegs, MdpMergeSavedRegs e.rb0 e.a e.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow e.spF e.rem ∗
          ptsToU32 (e.spF + tag.spOff) .full val ∗
          MdpCur e.spF (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.spec.tagByte val).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.spec.tagByte val).length) e.dq rest ∗
          m.Heap pa sa ∗ (ptsTo curPtr e.dq (encodeProto3U32 tag.spec.tagByte val) ∗ Frame)) post) :
    Reaches onExit (mdpPc pl (BitVec.ofNat 64 (0x209c + tag.spec.targetLocalOff)))
      (ctx ∗ regsOwn rJt ∗ StackBelow e.spF e.rem ∗
        MdpCur e.spF (curPtr + 1#64) (encodeVarint (val.zeroExtend 64) ++ rest) ∗
        ptsTo (curPtr + 1#64) e.dq (encodeVarint (val.zeroExtend 64) ++ rest) ∗
        m.Heap pa sa ∗ ptsTo curPtr e.dq [tag.spec.tagByte] ∗
        ptsToU32 (e.spF + tag.spOff) .full 0#32 ∗ Frame) post := by
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hdec_st := (chainMergeSubStack_bounds m pops).1; have hrem := e.hrem
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl _ => ?_
  have hlen_c1 : (encodeVarint (val.zeroExtend 64)).length + rest.length < 2 ^ 64 := by
    simp only [encodeProto3U32, hv0, ↓reduceIte, List.length_append, List.length_cons,
      List.length_nil] at hlen62; omega
  obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3U32_cursor_split curPtr e.dq hv0 hlen62
  have hsp_j := hsJt.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
  have hr_j : rJt = { rJt with
      x0 := 0#64, sp := e.spF, x29 := e.spF + 0xc80#64 } := by
    cases rJt; dsimp [MdpPrevEnv.spF] at hx0Jt hsp_j hx29_j; subst hx0Jt hsp_j hx29_j; rfl
  let loff := tag.spec.targetLocalOff; let voff := loff + 8
  have henc_call := liftMdpAtomOk wsMdpWin_209c 0x209c
    (ws_handshake_decode_varint_encode_ok m (e.spF + 0xbe8#64) (e.spF + 0x920#64) (curPtr + 1#64) e.dq
      (val.zeroExtend 64) rest pa sa e.hpl e.hctx e.hwire
      (e.hslow (e.spF + 0xbe8#64) (e.spF + 0x920#64) (curPtr + 1#64) .full e.dq
        (encodeVarint (val.zeroExtend 64) ++ rest) pa sa))
  cases tag <;> (
    dsimp only [SsU32Tag.spec, SsU32Tag.spOff] at hlen_seg hsplit2 hcomb_seg hk ⊢
    refine reaches_with_wsMdp wsMdpWin_209c 0x209c loff e.hpl.no_veneers e.hctx (by decide)
      (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have hv := hven wsMdpWin_209c.id voff
    dsimp only [loff, voff, SsU32Tag.spec, Nat.reduceAdd] at hv ⊢
    rw [hr_j]; dsimp only [MdpPrevEnv.spF, EmptyVecU8]; sym_steps
    rw [show ((e.rb0.sp - 0xce0#64) + 0xc80#64) - 152#64 = (e.rb0.sp - 0xce0#64) + 0xbe8#64 by bv_omega]
    sym_call henc_call
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›; have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
    sym_open_inv as ⟨hx0_2, hx1_2⟩; sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, hrem_bd⟩
    rw [hlen_seg] at hrem_bd ⊢; rw [hsplit2, hx0_2, hx1_2])
  · sym_steps; sym_bind_regs rS; refine reaches_exit_sub pl ctx 0x2408#64 ?_
    sep_rw [pack_mdp_cursor hbpp hsl hrem_bd]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
      ss_u32_store_tail e .ver val rS _ post (by decide) (mdpMergeSavedRegs_postCall rS hsJt hs2) rfl
        fun rOut hsOut => Reaches.mono_pre (by rw [← hcomb_seg]; sep_frame) (hk rOut hsOut)
  · dsimp only [ptsToU32]; sym_steps to 0x4c; sym_bind_regs rOut
    refine reaches_exit_sub pl ctx 0x20e8#64 ?_
    sep_rw [pack_mdp_cursor hbpp hsl hrem_bd]
    refine Reaches.mono_pre ?_ (hk rOut (mdpMergeSavedRegs_postCall rOut hsJt hs2))
    dsimp only [ptsToU32, MdpPrevEnv.spF]; rw [← hcomb_seg]; sep_frame
  · sym_steps; sym_bind_regs rS; refine reaches_exit_sub pl ctx 0x2548#64 ?_
    sep_rw [pack_mdp_cursor hbpp hsl hrem_bd]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
      ss_u32_store_tail e .remReg val rS _ post (by decide) (mdpMergeSavedRegs_postCall rS hsJt hs2) rfl
        fun rOut hsOut => Reaches.mono_pre (by rw [← hcomb_seg]; sep_frame) (hk rOut hsOut)
  · sym_steps; sym_bind_regs rS; refine reaches_exit_sub pl ctx 0x2540#64 ?_
    sep_rw [pack_mdp_cursor hbpp hsl hrem_bd]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
      ss_u32_store_tail e .locReg val rS _ post (by decide) (mdpMergeSavedRegs_postCall rS hsJt hs2) rfl
        fun rOut hsOut => Reaches.mono_pre (by rw [← hcomb_seg]; sep_frame) (hk rOut hsOut)

private theorem ss_step_u32_at_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops)
    (tag : SsU32Tag) (val : BitVec 32) (curPtr : BitVec 64) (rest : List (BitVec 8))
    (pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hlen62 : (encodeProto3U32 tag.spec.tagByte val ++ rest).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hs : MdpMergeSavedRegs e.rb0 e.a e.prevBuf r)
    (hk : ∀ rOut : MachineRegs, MdpMergeSavedRegs e.rb0 e.a e.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow e.spF e.rem ∗
          ptsToU32 (e.spF + tag.spOff) .full val ∗
          MdpCur e.spF (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.spec.tagByte val).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3U32 tag.spec.tagByte val).length) e.dq rest ∗
          m.Heap pa sa ∗ (ptsTo curPtr e.dq (encodeProto3U32 tag.spec.tagByte val) ∗ Frame)) post) :
    Reaches onExit (mdpPc pl 0x20e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF e.rem ∗
        ptsToU32 (e.spF + tag.spOff) .full 0#32 ∗
        MdpCur e.spF curPtr (encodeProto3U32 tag.spec.tagByte val ++ rest) ∗
        ptsTo curPtr e.dq (encodeProto3U32 tag.spec.tagByte val ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  by_cases hv0 : val = 0#32
  · subst hv0
    simp only [encodeProto3U32, ↓reduceIte, List.nil_append, List.length_nil] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr e.dq]; sep_frame) (hk r hs)
  have hlist_eq : encodeProto3U32 tag.spec.tagByte val ++ rest =
      tag.spec.tagByte :: (encodeVarint (val.zeroExtend 64) ++ rest) := by
    simp [encodeProto3U32, hv0]
  have hlen62' := hlen62; rw [hlist_eq] at hlen62 ⊢
  refine Reaches.mono_pre (by sep_frame) <|
    mdp_step_tag_from_20e8 e tag.spec curPtr (encodeVarint (val.zeroExtend 64) ++ rest) pa sa r
      (ptsToU32 (e.spF + tag.spOff) .full 0#32 ∗ Frame) post hlen62 hp72 hs72 hs
      fun rJt hsJt hx0Jt _ => Reaches.mono_pre (by sep_frame)
        (ss_u32_at_jt e tag val curPtr rest pa sa rJt Frame post hv0 hlen62' hp72 hs72 hsJt
          (by cases tag <;> exact hx0Jt) hk)

private inductive SsBytesTag | localIk | remoteIk | rootKey | aliceBk | pqState
  deriving DecidableEq

private def SsBytesTag.spec : SsBytesTag → MdpTagSpec
  | .localIk => { tagByte := 0x12#8, tagVal := 18#64, wireVal := 2#64, idx := 1, targetLocalOff := 0x1b8 }
  | .remoteIk => { tagByte := 0x1a#8, tagVal := 26#64, wireVal := 2#64, idx := 2, targetLocalOff := 0x1a4 }
  | .rootKey => { tagByte := 0x22#8, tagVal := 34#64, wireVal := 2#64, idx := 3, targetLocalOff := 0x17c }
  | .aliceBk => { tagByte := 0x6a#8, tagVal := 106#64, wireVal := 2#64, idx := 12, targetLocalOff := 0xc0 }
  | .pqState => { tagByte := 0x7a#8, tagVal := 122#64, wireVal := 2#64, idx := 14, targetLocalOff := 0xec }

private def SsBytesTag.spOff : SsBytesTag → BitVec 64
  | .localIk => 0x930#64 | .remoteIk => 0x948#64 | .rootKey => 0x960#64
  | .aliceBk => 0x990#64 | .pqState => 0x9a8#64

private theorem ss_bytes_at_jt {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre)
    (tag : SsBytesTag) (fieldBs rest : List (BitVec 8)) (curPtr : BitVec 64)
    (pa sa : Nat) (rJt : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hnil : fieldBs.length ≠ 0) (h24 : fieldBs.length ≤ 2 ^ 24)
    (hlen62 : (encodeProto3Bytes tag.spec.tagByte fieldBs ++ rest).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa)
    (hpa_bm : bytesMergeFreshPhys fieldBs.length ≤ pa)
    (hsa_bm : bytesMergeFreshSlots fieldBs.length ≤ sa)
    (hsJt : MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf rJt) (hx0Jt : rJt.x0 = 2#64)
    (hk : ∀ rOut : MachineRegs, MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow ep.base.spF ep.base.rem ∗
          RustVecU8Own m.Block (ep.base.spF + tag.spOff) .full fieldBs ∗
          MdpCur ep.base.spF
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.spec.tagByte fieldBs).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.spec.tagByte fieldBs).length) ep.base.dq rest ∗
          m.Heap (pa - bytesMergeFreshPhys fieldBs.length) (sa - bytesMergeFreshSlots fieldBs.length) ∗
          (ptsTo curPtr ep.base.dq (encodeProto3Bytes tag.spec.tagByte fieldBs) ∗ Frame)) post) :
    let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
    Reaches onExit (mdpPc pl (BitVec.ofNat 64 (0x209c + tag.spec.targetLocalOff)))
      (ctx ∗ regsOwn rJt ∗ StackBelow ep.base.spF ep.base.rem ∗
        MdpCur ep.base.spF (curPtr + 1#64) (vBs ++ (fieldBs ++ rest)) ∗
        ptsTo (curPtr + 1#64) ep.base.dq (vBs ++ (fieldBs ++ rest)) ∗
        m.Heap pa sa ∗ ptsTo curPtr ep.base.dq [tag.spec.tagByte] ∗
        EmptyVecU8 (ep.base.spF + tag.spOff) ∗ Frame) post := by
  intro vBs; let e := ep.base
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hvec24 : (e.spF + tag.spOff).toNat + 24 ≤ 2 ^ 64 := by
    cases tag <;> (dsimp only [SsBytesTag.spOff, MdpPrevEnv.spF]; bv_omega)
  have hpos : 1 ≤ fieldBs.length := by omega
  have hmax := rawVecGrowCap0_le_max h24
  have hbm_st := (chainMergeSubStack_bounds m pops).2.1; have hrem := e.hrem
  have hlen_bm : vBs.length + (fieldBs.length + rest.length) < 2 ^ 62 := by
    dsimp only [vBs]; simp [encodeProto3Bytes, hnil, List.length_append] at hlen62; omega
  obtain ⟨hlen_seg, _, hsplit2, hcomb_seg⟩ := proto3Bytes_cursor_split curPtr e.dq hnil hlen62
  have hsp_j := hsJt.1; have hx24_j := hsJt.2.2.2.2.2.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
  have hr_j : rJt = { rJt with
      x0 := 2#64, sp := e.spF, x24 := e.spF + 0x930#64, x29 := e.spF + 0xc80#64 } := by
    cases rJt; dsimp [MdpPrevEnv.spF] at hx0Jt hsp_j hx24_j hx29_j; subst hx0Jt hsp_j hx24_j hx29_j; rfl
  let loff := tag.spec.targetLocalOff; let voff := loff + 8
  have hbm := liftMdpAtomOk wsMdpWin_209c 0x209c
    (handshake_bytes_merge_fresh_nonempty_ok m (e.spF + tag.spOff) 1#64
      (e.spF + 0xbe8#64) (e.spF + 0x920#64) (curPtr + 1#64) e.dq
      fieldBs rest pa sa e.hpl e.hctx ep.hrt_ctx ep.hm ep.hrt e.hwire e.hslow)
  cases tag <;> (
    dsimp only [SsBytesTag.spec, SsBytesTag.spOff, MdpPrevEnv.spF] at hvec24 hlen_seg hsplit2 hcomb_seg hbm hk ⊢
    refine reaches_with_wsMdp wsMdpWin_209c 0x209c loff e.hpl.no_veneers e.hctx (by decide)
      (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have hv := hven wsMdpWin_209c.id voff
    dsimp only [loff, voff, SsBytesTag.spec, Nat.reduceAdd] at hv ⊢
    rw [hr_j]; dsimp only [MdpPrevEnv.spF, EmptyVecU8, MdpCur]; sym_steps
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [show ((e.rb0.sp - 0xce0#64) + 0xc80#64) - 152#64 = (e.rb0.sp - 0xce0#64) + 0xbe8#64 by bv_omega]
    sym_call hbm
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›; have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
    sym_open_inv as ⟨hx0_2⟩; rw [hlen_seg, hsplit2, hx0_2]; sym_steps to 0x4c; sym_bind_regs rOut
    refine reaches_exit_sub pl ctx 0x20e8#64 ?_
    refine Reaches.mono_pre ?_ (hk rOut (mdpMergeSavedRegs_postCall rOut hsJt hs2))
    dsimp only [MdpCur]; rw [← hcomb_seg]; sep_frame)

private theorem ss_step_bytes_at_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre)
    (tag : SsBytesTag) (fieldBs rest : List (BitVec 8)) (curPtr : BitVec 64)
    (pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (h24 : fieldBs.length ≤ 2 ^ 24)
    (hlen62 : (encodeProto3Bytes tag.spec.tagByte fieldBs ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + proto3BytesDecodePhys fieldBs ≤ pa)
    (hsa : mallocSlotsCost 72 + proto3BytesDecodeSlots fieldBs ≤ sa)
    (hs : MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf r)
    (hk : ∀ rOut : MachineRegs, MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow ep.base.spF ep.base.rem ∗
          RustVecU8Own m.Block (ep.base.spF + tag.spOff) .full fieldBs ∗
          MdpCur ep.base.spF
            (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.spec.tagByte fieldBs).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeProto3Bytes tag.spec.tagByte fieldBs).length) ep.base.dq rest ∗
          m.Heap (pa - proto3BytesDecodePhys fieldBs) (sa - proto3BytesDecodeSlots fieldBs) ∗
          (ptsTo curPtr ep.base.dq (encodeProto3Bytes tag.spec.tagByte fieldBs) ∗ Frame)) post) :
    Reaches onExit (mdpPc pl 0x20e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow ep.base.spF ep.base.rem ∗
        EmptyVecU8At ep.base.spF tag.spOff ∗
        MdpCur ep.base.spF curPtr (encodeProto3Bytes tag.spec.tagByte fieldBs ++ rest) ∗
        ptsTo curPtr ep.base.dq (encodeProto3Bytes tag.spec.tagByte fieldBs ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  let e := ep.base; dsimp only [EmptyVecU8At]
  rw [← BitVec.add_assoc e.spF tag.spOff 8#64, ← BitVec.add_assoc e.spF tag.spOff 16#64]
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hvec24 : (e.spF + tag.spOff).toNat + 24 ≤ 2 ^ 64 := by
    cases tag <;> (dsimp only [SsBytesTag.spOff, MdpPrevEnv.spF]; bv_omega)
  by_cases hnil : fieldBs.length = 0
  · have hf0 : fieldBs = [] := List.eq_nil_of_length_eq_zero hnil; subst hf0
    simp only [encodeProto3Bytes, proto3BytesDecodePhys, proto3BytesDecodeSlots,
      List.length_nil, ↓reduceIte, List.nil_append, Nat.sub_zero] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    sep_rw [pack_empty_vec_u8 (block := m.Block) (hdrPtr := e.spF + tag.spOff) (bufPtr := 1#64)
      hvec24 (by decide)]
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr e.dq]; sep_frame) (hk r hs)
  let vBs := encodeVarint (BitVec.ofNat 64 fieldBs.length)
  have hlist_eq : encodeProto3Bytes tag.spec.tagByte fieldBs ++ rest =
      tag.spec.tagByte :: (vBs ++ (fieldBs ++ rest)) := by
    simp [encodeProto3Bytes, hnil, vBs]
  simp only [proto3BytesDecodePhys, proto3BytesDecodeSlots, hnil, ↓reduceIte] at hpa hsa hk ⊢
  have hlen62' := hlen62; rw [hlist_eq] at hlen62 ⊢
  refine Reaches.mono_pre (by dsimp only [EmptyVecU8, MdpCur]; sep_frame) <|
    mdp_step_tag_from_20e8 e tag.spec curPtr (vBs ++ (fieldBs ++ rest)) pa sa r
      (EmptyVecU8 (e.spF + tag.spOff) ∗ Frame) post
      hlen62 (by omega) (by omega) hs fun rJt hsJt hx0Jt _ =>
        Reaches.mono_pre (by dsimp only [MdpCur]; sep_frame)
          (ss_bytes_at_jt ep tag fieldBs rest curPtr pa sa rJt Frame post
            hnil h24 hlen62' (by omega) (by omega) (by omega) (by omega) hsJt
            (by cases tag <;> exact hx0Jt) hk)

/-! ## 3. `senderChain` (`Option<Chain>`) & `receiverChains` (`Vec<Chain>`) Steps -/

private def senderChainTagSpec : MdpTagSpec :=
  { tagByte := 0x32#8, tagVal := 50#64, wireVal := 2#64, idx := 5, targetLocalOff := 0x100 }

private def receiverChainTagSpec : MdpTagSpec :=
  { tagByte := 0x3a#8, tagVal := 58#64, wireVal := 2#64, idx := 6, targetLocalOff := 0x1cc }

private theorem ss_step_opt_chain_at_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre)
    (optCh : Option ProtoChainData) (rest : List (BitVec 8)) (curPtr : BitVec 64)
    (pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hbody24 : ∀ ch, optCh = some ch → (encodeChainRaw ch).length ≤ 2 ^ 24)
    (hch_b : ∀ ch, optCh = some ch → ProtoChainSmall64Bounded ch)
    (hlen62 : (encodeOptChain optCh ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + optChainDecodePhys pops optCh ≤ pa)
    (hsa : mallocSlotsCost 72 + optChainDecodeSlots pops optCh ≤ sa)
    (hs : MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf r)
    (hk : ∀ (rOut : MachineRegs) (pa' sa' : Nat),
      MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf rOut →
      pa - optChainDecodePhys pops optCh ≤ pa' → sa - optChainDecodeSlots pops optCh ≤ sa' →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow ep.base.spF ep.base.rem ∗
          ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
          OptProtoChainOwn m.Block (ep.base.spF + 0x9c0#64) .full optCh ∗
          MdpCur ep.base.spF (curPtr + BitVec.ofNat 64 (encodeOptChain optCh).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeOptChain optCh).length) ep.base.dq rest ∗
          m.Heap pa' sa' ∗ (ptsTo curPtr ep.base.dq (encodeOptChain optCh) ∗ Frame)) post) :
    Reaches onExit (mdpPc pl 0x20e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow ep.base.spF ep.base.rem ∗
        ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
        ptsToU64 (ep.base.spF + 0x9c0#64) .full vecNoneNicheWord ∗
        ptsToUninit (ep.base.spF + 0x9c8#64) 96 ∗
        MdpCur ep.base.spF curPtr (encodeOptChain optCh ++ rest) ∗
        ptsTo curPtr ep.base.dq (encodeOptChain optCh ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  let e := ep.base
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hrem := e.hrem
  cases optCh with
  | none =>
    simp only [encodeOptChain, optChainDecodePhys, optChainDecodeSlots,
      List.nil_append, List.length_nil, Nat.sub_zero] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    refine reaches_mat_uninit (e.spF + 0x9c8#64) 96 (by sep_frame; exact Entails.rfl) fun tail96 ht96 => ?_
    have hpack_none :
        (ptsToU64 (e.spF + 0x9c0#64) .full vecNoneNicheWord ∗ ptsTo (e.spF + 0x9c8#64) .full tail96) ⊢
        OptProtoChainOwn m.Block (e.spF + 0x9c0#64) .full none := by
      dsimp only [OptProtoChainOwn]
      have h104 : (e.spF + 0x9c0#64).toNat + 104 ≤ 2 ^ 64 := by dsimp [MdpPrevEnv.spF]; bv_omega
      refine Entails.trans ?_ (sepExists_intro _ tail96)
      rw [show (e.spF + 0x9c0#64) + 8#64 = e.spF + 0x9c8#64 by bv_omega]
      exact pure_sepConj_intro_left ⟨h104, ht96⟩ Entails.rfl
    sep_rw [hpack_none]
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr e.dq]; sep_frame)
      (hk r pa sa hs (Nat.le_refl _) (Nat.le_refl _))
  | some ch =>
    let body := encodeChainRaw ch; let vBs := encodeVarint (BitVec.ofNat 64 body.length)
    have hlist_eq : encodeOptChain (some ch) ++ rest = 0x32#8 :: (vBs ++ (body ++ rest)) := by
      simp [encodeOptChain, encodeDelimited, body, vBs]
    simp only [optChainDecodePhys, optChainDecodeSlots] at hpa hsa hk ⊢
    rw [hlist_eq] at hlen62 ⊢
    obtain ⟨hlen_seg, hsplit2, hcomb_seg⟩ := delimited_cursor_split curPtr e.dq 0x32#8 body rest hlen62
    refine Reaches.mono_pre (by dsimp only [MdpCur]; sep_frame) <|
      mdp_step_tag_from_20e8 e senderChainTagSpec curPtr (vBs ++ (body ++ rest)) pa sa r
        (ptsToU128 (e.spF + 0xc0#64) .full cst16Off20Val ∗
          ptsToU64 (e.spF + 0x9c0#64) .full vecNoneNicheWord ∗
          ptsToUninit (e.spF + 0x9c8#64) 96 ∗ Frame) post
        hlen62 (by omega) (by omega) hs fun rJt hsJt hx0Jt _ => ?_
    have hu96 := ptsToUninit_eq_chunks (e.spF + 0x9c8#64) [8, 16, 8, 16, 8, 16, 24] (by decide)
      (by dsimp [MdpPrevEnv.spF]; bv_omega)
    simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
      BitVec.add_assoc, BitVec.reduceAdd] at hu96
    rw [hu96]
    refine reaches_mat_uninit (e.spF + 0xa10#64) 24 (by sep_frame; exact Entails.rfl) fun tail24 ht24 => ?_
    refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x100 e.hpl.no_veneers e.hctx (by decide)
      (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
    have _ := hsub; have _ := hven wsMdpWin_209c.id 0x138
    have hsp_j := hsJt.1; have hx24_j := hsJt.2.2.2.2.2.1; have hx21_j := hsJt.2.2.2.2.2.2.2.2.1
    have hx28_j := hsJt.2.2.2.2.2.2.2.2.2.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
    have hr_j : rJt = { rJt with
        x0 := 2#64, sp := e.spF, x24 := e.spF + 0x930#64,
        x21 := e.spF + 0x930#64, x28 := 1#64, x29 := e.spF + 0xc80#64 } := by
      cases rJt; dsimp only [MdpPrevEnv.spF, senderChainTagSpec] at hx0Jt hsp_j hx24_j hx21_j hx28_j hx29_j ⊢
      rw [hx0Jt, hsp_j, hx24_j, hx21_j, hx28_j, hx29_j]
    rw [hr_j]; dsimp only [MdpPrevEnv.spF, vecNoneNicheWord]
    sym_steps to 0x130; sym_steps 2
    rw [show ((e.rb0.sp - 0xce0#64) + 0xc80#64) - 152#64 = (e.rb0.sp - 0xce0#64) + 0xbe8#64 by bv_omega,
      show BitVec.ofNat 64 (2352 + 144) = 0x9c0#64 from rfl,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
      cst16Off20Val_split ((e.rb0.sp - 0xce0#64) + 0xa00#64),
      ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq ((e.rb0.sp - 0xce0#64) + 0x9d0#64) 0#64 0#64,
      ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq ((e.rb0.sp - 0xce0#64) + 0x9e8#64) 0#64 0#64]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have h9c0_104 : (e.spF + 0x9c0#64).toNat + 104 ≤ 2 ^ 64 := by dsimp [MdpPrevEnv.spF]; bv_omega
    have h9c0_al : (e.spF + 0x9c0#64).toNat % 8 = 0 := by dsimp [MdpPrevEnv.spF]; bv_omega
    have hpack_hdr := pack_empty_protoChainHdr (block := m.Block) h9c0_104 ht24
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hdr; sep_rw [hpack_hdr]
    have hlen_cm_add : (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length +
        ((encodeChainRaw ch).length + rest.length) < 2 ^ 62 := by
      simp [List.length_append, vBs, body] at hlen62 ⊢; omega
    have _ := hbody24 ch rfl; have _ := hch_b ch rfl
    sym_call (liftMdpAtomOk wsMdpWin_209c 0x209c
      (handshake_chain_merge_fresh_ok m ep.hpool pops (e.spF + 0x9c0#64)
        (e.spF + 0xbe8#64) (e.spF + 0x920#64) (curPtr + 1#64) e.dq
        ch rest pa sa e.hpl e.hctx ep.hrt_ctx ep.hrt ep.pext))
    have hcs2 : CalleeSavedPreserved _ _ := ‹_›; have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
    sym_open_inv as ⟨pa', sa', hx0_2, hpa', hsa'⟩
    rw [show (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length + (encodeChainRaw ch).length =
          vBs.length + body.length from rfl, hlen_seg,
      show encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ (encodeChainRaw ch ++ rest) =
          vBs ++ (body ++ rest) from rfl, hsplit2, hx0_2]
    sym_steps to 0x4c; sym_bind_regs rOut
    refine reaches_exit_sub pl ctx 0x20e8#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
    refine Reaches.mono_pre ?_ (hk rOut pa' sa' (mdpMergeSavedRegs_postCall rOut hsJt hs2) hpa' hsa')
    dsimp only [OptProtoChainOwn, encodeOptChain, MdpCur]; rw [← hcomb_seg]; sep_frame

private theorem ss_copy_rchain_at_20fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops)
    (cap' : Nat) (bufPtr' : BitVec 64) (ch : ProtoChainData) (chs : List ProtoChainData)
    (chRaw c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)) (H : SepProp)
    (pa' sa' : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hlt_cap : chs.length < cap') (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16)
    (hc3 : c3.length = 16) (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 8)
    (hcat : chRaw = c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6))))))
    (hreconst : ∀ dst : BitVec 64, dst.toNat + 104 ≤ 2 ^ 64 →
      (ptsTo dst .full chRaw ∗ H ⊢ ProtoChainOwn m.Block dst .full ch))
    (hs : MdpMergeSavedRegs e.rb0 e.a e.prevBuf r) (hx22 : r.x22 = BitVec.ofNat 64 chs.length)
    (hk : ∀ rOut : MachineRegs, MdpMergeSavedRegs e.rb0 e.a e.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow e.spF e.rem ∗
          VecProtoChainOwn m.Block (e.spF + 0x978#64) .full (chs ++ [ch]) ∗
          ptsToUninit (e.spF + 0xa90#64) 104 ∗ ptsToUninit (e.spF + 0xbf0#64) 104 ∗
          m.Heap pa' sa' ∗ Frame) post) :
    Reaches onExit (mdpPc pl 0x209c#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF e.rem ∗
        ptsToU64 (e.spF + 0x978#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (e.spF + 0x980#64) .full bufPtr' ∗
        ptsToU64 (e.spF + 0x988#64) .full (BitVec.ofNat 64 chs.length) ∗
        ProtoChainSliceOwn m.Block bufPtr' .full chs ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * chs.length)) (104 * (cap' - chs.length)) ∗
        m.Block bufPtr' (104 * cap') ∗
        ptsTo (e.spF + 0xa90#64) .full chRaw ∗ ptsTo (e.spF + 0xbf0#64) .full chRaw ∗
        H ∗ m.Heap pa' sa' ∗ Frame) post := by
  subst hcat
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  let len := chs.length; let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp [len]; omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by
    dsimp only [dst]; rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h104_lt64,
      Nat.mod_eq_of_lt (by dsimp [len]; omega : bufPtr'.toNat + 104 * len < 2 ^ 64)]
    dsimp [len]; omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1)))) := by
    have hsplit := uninit_split_at bufPtr' (104 * len) 104 (104 * cap') (by dsimp [len]; omega) hbp_bd
    rwa [show 104 * cap' - 104 * len = 104 * (cap' - len) by dsimp [len]; omega,
      show 104 * len + 104 = 104 * (len + 1) by dsimp [len]; omega,
      show 104 * cap' - 104 * (len + 1) = 104 * (cap' - (len + 1)) by dsimp [len]; omega] at hsplit
  rw [ptsTo_chunks_104 (e.spF + 0xa90#64) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6,
    show bufPtr' + BitVec.ofNat 64 (104 * chs.length) = dst from rfl,
    show cap' - chs.length = cap' - len from rfl, hu_tail, uninit_chunks_104 dst hdst104]
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0 e.hpl.no_veneers e.hctx (by decide)
    (by decide) (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have hsp_r := hs.1; have hx27_r := hs.2.2.2.2.1
  have hr_eq : r = { r with
      sp := e.spF, x22 := BitVec.ofNat 64 len, x27 := e.spF + 0xa90#64 } := by
    cases r; dsimp [MdpPrevEnv.spF, len] at hsp_r hx22 hx27_r; subst hsp_r hx22 hx27_r; rfl
  rw [hr_eq]; dsimp only [MdpPrevEnv.spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hlen_succ : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; dsimp [len]; omega
  have hmadd : bufPtr' + BitVec.ofNat 64 len * 104#64 = dst := madd_104_eq bufPtr' len h104_lt64
  sym_steps 4
  rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 104#64) = 104#64 from rfl, hmadd]
  sym_steps to 0x4c; sym_bind_regs rOut
  refine reaches_exit_sub pl ctx 0x20e8#64 ?_
  rw [leBytes128_of_len16 hc0, leBytes128_of_len16 hc1, leBytes128_of_len16 hc2,
    leBytes128_of_len16 hc3, leBytes128_of_len16 hc4, leBytes128_of_len16 hc5,
    leBytes64_of_len8 hc6, hlen_succ]
  have hdst_comb := (ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  have hsrc_comb := (ptsTo_chunks_104 (e.spF + 0xa90#64) .full c0 c1 c2 c3 c4 c5 c6
    hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  simp only [MdpPrevEnv.spF, BitVec.add_assoc, BitVec.reduceAdd] at hsrc_comb
  sep_rw [Entails.of_eq hdst_comb]; sep_rw [Entails.of_eq hsrc_comb]
  sep_rw [hreconst dst hdst104]
  sep_rw [Entails.of_eq (protoChainSliceOwn_append m.Block .full chs ch bufPtr' h104_lt64).symm]
  have hraw104 : (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))).length = 104 := by
    simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6]
  refine reaches_forget_ptsTo (e.spF + 0xa90#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
  refine reaches_forget_ptsTo (e.spF + 0xbf0#64) 104 (by sep_frame; exact Entails.rfl) hraw104 ?_
  have hc_ne0 : cap' ≠ 0 := by omega
  have hpack_vec :
      (ptsToU64 (e.spF + 0x978#64) .full (BitVec.ofNat 64 cap') ∗
        ptsToU64 (e.spF + 0x980#64) .full bufPtr' ∗
        ptsToU64 (e.spF + 0x988#64) .full (BitVec.ofNat 64 (len + 1)) ∗
        ProtoChainSliceOwn m.Block bufPtr' .full (chs ++ [ch]) ∗
        ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1))) (104 * (cap' - (len + 1))) ∗
        m.Block bufPtr' (104 * cap')) ⊢
      VecProtoChainOwn m.Block (e.spF + 0x978#64) .full (chs ++ [ch]) := by
    unfold VecProtoChainOwn
    have hhdr24 : (e.spF + 0x978#64).toNat + 24 ≤ 2 ^ 64 := by dsimp [MdpPrevEnv.spF]; bv_omega
    have hlen_app : (chs ++ [ch]).length = len + 1 := by simp [len]
    refine Entails.trans ?_ (sepExists_intro _ cap')
    refine Entails.trans ?_ (sepExists_intro _ bufPtr')
    simp only [hc_ne0, ↓reduceIte, hlen_app, BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hhdr24, by dsimp [len]; omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
      (by sep_frame)
  sep_rw [hpack_vec]
  exact Reaches.mono_pre (by sep_frame) (hk rOut (mdpMergeSavedRegs_postCall rOut hs hs))

private theorem comb_104_pairs (base : BitVec 64) {c0 c1 c2 c3 c4 c5 c6 : List (BitVec 8)}
    (hc0 : c0.length = 16) (hc1 : c1.length = 16) (hc2 : c2.length = 16)
    (hc3 : c3.length = 16) (hc4 : c4.length = 16) (hc5 : c5.length = 16) (hc6 : c6.length = 8) :
    (ptsTo base .full (c0 ++ c1) ∗ ptsTo (base + 32#64) .full (c2 ++ c3) ∗
      ptsTo (base + 64#64) .full (c4 ++ c5) ∗ ptsTo (base + 96#64) .full c6) =
    ptsTo base .full (c0 ++ (c1 ++ (c2 ++ (c3 ++ (c4 ++ (c5 ++ c6)))))) := by
  have h456 := (ptsTo_append (addr := base + 64#64) (dq := .full)
    (bs1 := c4 ++ c5) (bs2 := c6) (by simp [hc4, hc5, hc6])).symm
  rw [show (c4 ++ c5).length = 32 by simp [hc4, hc5],
    show (base + 64#64) + BitVec.ofNat 64 32 = base + 96#64 by bv_omega] at h456
  have h23 := (ptsTo_append (addr := base + 32#64) (dq := .full)
    (bs1 := c2 ++ c3) (bs2 := (c4 ++ c5) ++ c6) (by simp [hc2, hc3, hc4, hc5, hc6])).symm
  rw [show (c2 ++ c3).length = 32 by simp [hc2, hc3],
    show (base + 32#64) + BitVec.ofNat 64 32 = base + 64#64 by bv_omega] at h23
  have h01 := (ptsTo_append (addr := base) (dq := .full)
    (bs1 := c0 ++ c1) (bs2 := (c2 ++ c3) ++ ((c4 ++ c5) ++ c6))
    (by simp [hc0, hc1, hc2, hc3, hc4, hc5, hc6])).symm
  rw [show (c0 ++ c1).length = 32 by simp [hc0, hc1],
    show base + BitVec.ofNat 64 32 = base + 32#64 from rfl] at h01
  rw [h456, h23, h01]; simp only [List.append_assoc]

private theorem ss_rchain_grow_and_copy {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre)
    (ch : ProtoChainData) (chs : List ProtoChainData)
    (pa1 sa1 : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hchs64 : chs.length ≤ 64)
    (hpa_g : pops.callPhys ≤ pa1) (hsa_g : pops.callSlots ≤ sa1)
    (hs : MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf r) (hx0 : r.x0 = 0#64)
    (hk : ∀ (rOut : MachineRegs) (pa2 sa2 : Nat),
      MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf rOut →
      pa1 - pops.callPhys ≤ pa2 → sa1 - pops.callSlots ≤ sa2 →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow ep.base.spF ep.base.rem ∗
          VecProtoChainOwn m.Block (ep.base.spF + 0x978#64) .full (chs ++ [ch]) ∗
          ptsToUninit (ep.base.spF + 0xa90#64) 104 ∗ ptsToUninit (ep.base.spF + 0xbf0#64) 104 ∗
          m.Heap pa2 sa2 ∗ Frame) post) :
    Reaches onExit (mdpPc pl 0x229c#64)
      (ctx ∗ regsOwn r ∗ StackBelow ep.base.spF ep.base.rem ∗
        VecProtoChainOwn m.Block (ep.base.spF + 0x978#64) .full chs ∗
        ptsToUninit (ep.base.spF + 0xa90#64) 104 ∗
        ProtoChainOwn m.Block (ep.base.spF + 0xbf0#64) .full ch ∗
        m.Heap pa1 sa1 ∗ Frame) post := by
  let e := ep.base
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hgrow_st : pops.callStack ≤ e.rem := by
    have := (chainMergeSubStack_bounds m pops).2.2; have := e.hrem; omega
  have h978_al : (e.spF + 0x978#64).toNat % 8 = 0 := by dsimp [MdpPrevEnv.spF]; bv_omega
  have h978_16 : (e.spF + 0x978#64).toNat + 16 ≤ 2 ^ 64 := by dsimp [MdpPrevEnv.spF]; bv_omega
  sep_rw [relocAny_protoChain m.Block .full ch (e.spF + 0xbf0#64)]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun chRaw => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
  refine reaches_sep_pure_left fun ⟨hraw104, hreconst⟩ => ?_
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ := split_bytes_104 hraw104
  have hc0_eq := (leBytes128_of_len16 hc0).symm; have hc1_eq := (leBytes128_of_len16 hc1).symm
  have hc2_eq := (leBytes128_of_len16 hc2).symm; have hc3_eq := (leBytes128_of_len16 hc3).symm
  have hc4_eq := (leBytes128_of_len16 hc4).symm; have hc5_eq := (leBytes128_of_len16 hc5).symm
  have hsrc_pairs :
      ptsTo (e.spF + 0xbf0#64) .full chRaw =
        (ptsTo (e.spF + 0xbf0#64) .full
            (leBytes128 (word128OfBytesLE c0 0) ++ leBytes128 (word128OfBytesLE c1 0)) ∗
          ptsTo (e.spF + 0xc10#64) .full
            (leBytes128 (word128OfBytesLE c2 0) ++ leBytes128 (word128OfBytesLE c3 0)) ∗
          ptsTo (e.spF + 0xc30#64) .full
            (leBytes128 (word128OfBytesLE c4 0) ++ leBytes128 (word128OfBytesLE c5 0)) ∗
          ptsTo (e.spF + 0xc50#64) .full c6) := by
    rw [hcat, ← comb_104_pairs (e.spF + 0xbf0#64) hc0 hc1 hc2 hc3 hc4 hc5 hc6,
      ← hc0_eq, ← hc1_eq, ← hc2_eq, ← hc3_eq, ← hc4_eq, ← hc5_eq]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hua90 := ptsToUninit_eq_chunks (e.spF + 0xa90#64) [32, 32, 32, 8] (by decide)
    (by dsimp [MdpPrevEnv.spF]; bv_omega)
  simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at hua90
  rw [hsrc_pairs, hua90]
  sym_open_inv [VecProtoChainOwn] as ⟨cap, bufPtr, hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x200 e.hpl.no_veneers e.hctx (by decide)
    (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven wsMdpWin_209c.id 0x238
  have hsp_r := hs.1; have hx27_r := hs.2.2.2.2.1; have hx24_r := hs.2.2.2.2.2.1
  have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with
      x0 := 0#64, sp := e.spF, x27 := e.spF + 0xa90#64,
      x24 := e.spF + 0x930#64, x29 := e.spF + 0xc80#64 } := by
    cases r; dsimp [MdpPrevEnv.spF] at hx0 hsp_r hx27_r hx24_r hx29_r
    subst hx0 hsp_r hx27_r hx24_r hx29_r; rfl
  rw [hr_eq]; dsimp only [MdpPrevEnv.spF]; sym_steps 2; sym_steps to 0x230
  rw [← hc0_eq, ← hc1_eq, ← hc2_eq, ← hc3_eq, ← hc4_eq, ← hc5_eq, leBytes64_of_len8 hc6]
  have hcomb_a90 := comb_104_pairs (e.spF + 0xa90#64) hc0 hc1 hc2 hc3 hc4 hc5 hc6
  have hcomb_bf0 := comb_104_pairs (e.spF + 0xbf0#64) hc0 hc1 hc2 hc3 hc4 hc5 hc6
  rw [← hcat] at hcomb_a90 hcomb_bf0
  simp only [MdpPrevEnv.spF, BitVec.add_assoc, BitVec.reduceAdd] at hcomb_a90 hcomb_bf0
  sep_rw [Entails.of_eq hcomb_a90]; sep_rw [Entails.of_eq hcomb_bf0]
  have hpost_copy : ∀ (newCap : Nat) (newBuf : BitVec 64) (pa2 sa2 : Nat) (rCopy : MachineRegs),
      chs.length < newCap → newCap < 2 ^ 63 → 104 * newCap < 2 ^ 63 →
      newBuf ≠ 0#64 → newBuf.toNat % 8 = 0 → newBuf.toNat + 104 * newCap ≤ 2 ^ 64 →
      pa1 - pops.callPhys ≤ pa2 → sa1 - pops.callSlots ≤ sa2 →
      MdpMergeSavedRegs e.rb0 e.a e.prevBuf rCopy → rCopy.x22 = BitVec.ofNat 64 chs.length →
      Reaches onExit (mdpPc pl 0x209c#64)
        (ctx ∗ regsOwn rCopy ∗ StackBelow e.spF e.rem ∗
          ptsToU64 (e.spF + 0x978#64) .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (e.spF + 0x980#64) .full newBuf ∗
          ptsToU64 (e.spF + 0x988#64) .full (BitVec.ofNat 64 chs.length) ∗
          ProtoChainSliceOwn m.Block newBuf .full chs ∗
          ptsToUninit (newBuf + BitVec.ofNat 64 (104 * chs.length)) (104 * (newCap - chs.length)) ∗
          m.Block newBuf (104 * newCap) ∗
          ptsTo (e.spF + 0xa90#64) .full chRaw ∗ ptsTo (e.spF + 0xbf0#64) .full chRaw ∗
          H ∗ m.Heap pa2 sa2 ∗ Frame) post :=
    fun newCap newBuf pa2 sa2 rCopy hlt h63 h104 hne hal hbd hpa2 hsa2 hsC hx22C =>
      ss_copy_rchain_at_20fc e newCap newBuf ch chs chRaw c0 c1 c2 c3 c4 c5 c6 H pa2 sa2 rCopy Frame post
        hlt h63 h104 hne hal hbd hc0 hc1 hc2 hc3 hc4 hc5 hc6 hcat hreconst hsC hx22C
        fun rOut hsOut => hk rOut pa2 sa2 hsOut (by omega) (by omega)
  sym_branch hbne_cap
  · have hlt_cap : chs.length < cap := by
      by_contra hge; have heq : chs.length = cap := by omega
      rw [heq] at hbne_cap; simp at hbne_cap
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]; sym_bind_regs rCopy
    refine reaches_exit_sub pl ctx 0x209c#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
    exact Reaches.mono_pre (by sep_frame) <| hpost_copy cap bufPtr pa1 sa1 rCopy hlt_cap hc63 h104c63
      hbp_ne hbp_al hbp_bd (by omega) (by omega) (mdpMergeSavedRegs_postCall rCopy hs hs) rfl
  · have heq_cap : chs.length = cap := by
      simp only [bne_eq_false_iff_eq] at hbne_cap
      have ht := congrArg BitVec.toNat hbne_cap
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : chs.length < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : cap < 2 ^ 64)] at ht; omega
    by_cases hc0_z : cap = 0
    · subst hc0_z
      have hchs_nil : chs = [] := List.eq_nil_of_length_eq_zero heq_cap
      simp only [↓reduceIte]; sym_steps 1
      rw [show BitVec.ofNat 64 (2352 + 72) = 0x978#64 from rfl]
      have hg_max : 104 * max 4 (2 * 0) < 2 ^ 62 := by decide
      sym_call (liftMdpSymOk wsMdpWin_209c 0x209c
        (ep.pext.grow_one_chain_ok (e.spF + 0x978#64) bufPtr 0 [] pa1 sa1 (by decide)))
      have hcsG : CalleeSavedPreserved _ _ := ‹_›; have hsG := mdpMergeSavedRegs_call2 hs hs hcsG
      sym_open_inv as ⟨newCap, newBuf, pa2, sa2, hgt0, hnc63, h104nc63, hnb_ne, hnb_al, hnb_bd, hpa2, hsa2⟩
      simp only [Nat.sub_zero, ptsTo_nil, emp_sepConj]; sym_steps 1; sym_bind_regs rCopy
      refine reaches_exit_sub pl ctx 0x209c#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
      refine Reaches.mono_pre ?_ <| hpost_copy newCap newBuf pa2 sa2 rCopy (by omega) hnc63 h104nc63
        hnb_ne hnb_al hnb_bd hpa2 hsa2 (mdpMergeSavedRegs_postCall rCopy hs hsG) rfl
      rw [hchs_nil, protoChainSliceOwn_nil m.Block newBuf .full]; dsimp only [List.length_nil]
      rw [Nat.mul_zero, Nat.sub_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, emp_sepConj]
      sep_frame
    · simp only [hc0_z, ↓reduceIte]
      sep_rw [relocAny_chainSlice m.Block .full chs (by omega) bufPtr]
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun usedBytes => ?_
      rw [sepExists_sepConj_left]; refine Reaches.exists_left fun Hsl => ?_
      refine reaches_sep_pure_left fun ⟨hub_len, hrec_sl⟩ => ?_
      sym_steps 1; rw [show BitVec.ofNat 64 (2352 + 72) = 0x978#64 from rfl,
        show 104 * chs.length = usedBytes.length by omega,
        show 104 * (cap - chs.length) = 104 * cap - usedBytes.length by omega]
      have hif_pre :
          (ptsTo bufPtr .full usedBytes ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
            m.Block bufPtr (104 * cap)) =
          (if cap = 0 then emp
           else ptsTo bufPtr .full usedBytes ∗
             ptsToUninit (bufPtr + BitVec.ofNat 64 usedBytes.length) (104 * cap - usedBytes.length) ∗
             m.Block bufPtr (104 * cap)) := by simp [hc0_z]
      sep_rw [Entails.of_eq hif_pre]
      have hg_le : usedBytes.length ≤ 104 * cap := by omega
      have hg_max : 104 * max 4 (2 * cap) < 2 ^ 62 := by
        by_cases h : 4 ≤ 2 * cap <;> [rw [Nat.max_eq_right h]; rw [Nat.max_eq_left (by omega)]] <;> omega
      sym_call (liftMdpSymOk wsMdpWin_209c 0x209c
        (ep.pext.grow_one_chain_ok (e.spF + 0x978#64) bufPtr cap usedBytes pa1 sa1 (by omega)))
      have hcsG : CalleeSavedPreserved _ _ := ‹_›; have hsG := mdpMergeSavedRegs_call2 hs hs hcsG
      sym_open_inv as ⟨newCap, newBuf, pa2, sa2, hgt_c, hnc63, h104nc63, hnb_ne, hnb_al, hnb_bd, hpa2, hsa2⟩
      rw [hub_len]; sep_rw [hrec_sl newBuf (by omega)]; sym_steps 1; sym_bind_regs rCopy
      refine reaches_exit_sub pl ctx 0x209c#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
      refine Reaches.mono_pre ?_ <| hpost_copy newCap newBuf pa2 sa2 rCopy (by omega) hnc63 h104nc63
        hnb_ne hnb_al hnb_bd hpa2 hsa2 (mdpMergeSavedRegs_postCall rCopy hs hsG) rfl
      rw [heq_cap, show 104 * newCap - 104 * cap = 104 * (newCap - cap) by omega]; sep_frame

private theorem ss_step_one_rchain_at_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre)
    (ch : ProtoChainData) (chs : List ProtoChainData) (rest : List (BitVec 8))
    (curPtr : BitVec 64) (pa sa : Nat) (r : MachineRegs) (Frame : SepProp)
    (post : BitVec 64 → SepProp)
    (hbody24 : (encodeChainRaw ch).length ≤ 2 ^ 24) (hch_b : ProtoChainSmall64Bounded ch)
    (hchs64 : chs.length ≤ 64)
    (hlen62 : (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + chainDecodePhys pops ch + pops.callPhys ≤ pa)
    (hsa : mallocSlotsCost 72 + chainDecodeSlots pops ch + pops.callSlots ≤ sa)
    (hs : MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf r)
    (hk : ∀ (rOut : MachineRegs) (pa' sa' : Nat),
      MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf rOut →
      pa - (chainDecodePhys pops ch + pops.callPhys) ≤ pa' →
      sa - (chainDecodeSlots pops ch + pops.callSlots) ≤ sa' →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow ep.base.spF ep.base.rem ∗
          ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
          VecProtoChainOwn m.Block (ep.base.spF + 0x978#64) .full (chs ++ [ch]) ∗
          ptsToUninit (ep.base.spF + 0xa90#64) 104 ∗ ptsToUninit (ep.base.spF + 0xbf0#64) 104 ∗
          MdpCur ep.base.spF
            (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 (encodeChainRaw ch)).length) rest ∗
          ptsTo (curPtr + BitVec.ofNat 64 (encodeDelimited 0x3a#8 (encodeChainRaw ch)).length) ep.base.dq rest ∗
          m.Heap pa' sa' ∗
          (ptsTo curPtr ep.base.dq (encodeDelimited 0x3a#8 (encodeChainRaw ch)) ∗ Frame)) post) :
    Reaches onExit (mdpPc pl 0x20e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow ep.base.spF ep.base.rem ∗
        ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
        VecProtoChainOwn m.Block (ep.base.spF + 0x978#64) .full chs ∗
        ptsToUninit (ep.base.spF + 0xa90#64) 104 ∗ ptsToUninit (ep.base.spF + 0xbf0#64) 104 ∗
        MdpCur ep.base.spF curPtr (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest) ∗
        ptsTo curPtr ep.base.dq (encodeDelimited 0x3a#8 (encodeChainRaw ch) ++ rest) ∗
        m.Heap pa sa ∗ Frame) post := by
  let e := ep.base
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hrem := e.hrem
  let body := encodeChainRaw ch; let vBs := encodeVarint (BitVec.ofNat 64 body.length)
  have hlist_eq : encodeDelimited 0x3a#8 body ++ rest = 0x3a#8 :: (vBs ++ (body ++ rest)) := by
    simp [encodeDelimited, body, vBs]
  rw [show encodeDelimited 0x3a#8 (encodeChainRaw ch) = encodeDelimited 0x3a#8 body from rfl,
    hlist_eq] at hlen62 ⊢
  obtain ⟨hlen_seg, hsplit2, hcomb_seg⟩ := delimited_cursor_split curPtr e.dq 0x3a#8 body rest hlen62
  refine Reaches.mono_pre (by dsimp only [MdpCur]; sep_frame) <|
    mdp_step_tag_from_20e8 e receiverChainTagSpec curPtr (vBs ++ (body ++ rest)) pa sa r
      (ptsToU128 (e.spF + 0xc0#64) .full cst16Off20Val ∗
        VecProtoChainOwn m.Block (e.spF + 0x978#64) .full chs ∗
        ptsToUninit (e.spF + 0xa90#64) 104 ∗ ptsToUninit (e.spF + 0xbf0#64) 104 ∗ Frame) post
      hlen62 (by omega) (by omega) hs fun rJt hsJt hx0Jt _ => ?_
  have hubf0 := ptsToUninit_eq_chunks (e.spF + 0xbf0#64) [16, 16, 16, 16, 16, 24] (by decide)
    (by dsimp [MdpPrevEnv.spF]; bv_omega)
  simp only [uninitChunks, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.reduceAdd,
    BitVec.add_assoc, BitVec.reduceAdd] at hubf0
  rw [hubf0]
  refine reaches_mat_uninit (e.spF + 0xc40#64) 24 (by sep_frame; exact Entails.rfl) fun tail24 ht24 => ?_
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x1cc e.hpl.no_veneers e.hctx (by decide)
    (by decide) (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven wsMdpWin_209c.id 0x1fc
  have hsp_j := hsJt.1; have hx27_j := hsJt.2.2.2.2.1; have hx24_j := hsJt.2.2.2.2.2.1
  have hx28_j := hsJt.2.2.2.2.2.2.2.2.2.1; have hx29_j := hsJt.2.2.2.2.2.2.2.2.2.2.1
  have hr_j : rJt = { rJt with
      x0 := 2#64, sp := e.spF, x27 := e.spF + 0xa90#64,
      x24 := e.spF + 0x930#64, x28 := 1#64, x29 := e.spF + 0xc80#64 } := by
    cases rJt; dsimp only [MdpPrevEnv.spF, receiverChainTagSpec] at hx0Jt hsp_j hx27_j hx24_j hx28_j hx29_j ⊢
    rw [hx0Jt, hsp_j, hx27_j, hx24_j, hx28_j, hx29_j]
  rw [hr_j]; dsimp only [MdpPrevEnv.spF]; sym_steps to 0x1fc
  rw [show ((e.rb0.sp - 0xce0#64) + 0xc80#64) - 144#64 = (e.rb0.sp - 0xce0#64) + 0xbf0#64 by bv_omega,
    show ((e.rb0.sp - 0xce0#64) + 0xc80#64) - 152#64 = (e.rb0.sp - 0xce0#64) + 0xbe8#64 by bv_omega,
    show BitVec.ofNat 64 (3056 + 16) = 0xc00#64 from rfl,
    show BitVec.ofNat 64 (2704 + 416) = 0xc30#64 from rfl,
    show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl,
    cst16Off20Val_split ((e.rb0.sp - 0xce0#64) + 0xc30#64),
    ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq ((e.rb0.sp - 0xce0#64) + 0xbf0#64) 0#64 1#64,
    ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq ((e.rb0.sp - 0xce0#64) + 0xc00#64) 0#64 0#64,
    ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq ((e.rb0.sp - 0xce0#64) + 0xc10#64) 1#64 0#64,
    ← LibsignalBinary.Proofs.Cli.HandshakeBase.ptsToU64_pair_eq ((e.rb0.sp - 0xce0#64) + 0xc20#64) 0#64 8#64]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have hbf0_104 : (e.spF + 0xbf0#64).toNat + 104 ≤ 2 ^ 64 := by dsimp [MdpPrevEnv.spF]; bv_omega
  have hbf0_al : (e.spF + 0xbf0#64).toNat % 8 = 0 := by dsimp [MdpPrevEnv.spF]; bv_omega
  have hpack_hdr := pack_empty_protoChainHdr (block := m.Block) hbf0_104 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_hdr; sep_rw [hpack_hdr]
  have hlen_cm_add : (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length +
      ((encodeChainRaw ch).length + rest.length) < 2 ^ 62 := by
    simp [List.length_append, vBs, body] at hlen62 ⊢; omega
  have _ : mallocPhysCost 72 + chainDecodePhys pops ch ≤ pa := by omega
  have _ : mallocSlotsCost 72 + chainDecodeSlots pops ch ≤ sa := by omega
  sym_call (liftMdpAtomOk wsMdpWin_209c 0x209c
    (handshake_chain_merge_fresh_ok m ep.hpool pops (e.spF + 0xbf0#64)
      (e.spF + 0xbe8#64) (e.spF + 0x920#64) (curPtr + 1#64) e.dq
      ch rest pa sa e.hpl e.hctx ep.hrt_ctx ep.hrt ep.pext))
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›; have hs2 := mdpMergeSavedRegs_call2 hsJt hsJt hcs2
  sym_open_inv as ⟨pa1, sa1, hx0_2, hpa1, hsa1⟩
  rw [show (encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length)).length + (encodeChainRaw ch).length =
        vBs.length + body.length from rfl, hlen_seg,
    show encodeVarint (BitVec.ofNat 64 (encodeChainRaw ch).length) ++ (encodeChainRaw ch ++ rest) =
        vBs ++ (body ++ rest) from rfl, hsplit2, hx0_2]
  sym_bind_regs r200
  refine reaches_exit_sub pl ctx 0x229c#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl) <|
    ss_rchain_grow_and_copy ep ch chs pa1 sa1 r200 _ post hchs64 (by omega) (by omega)
      (mdpMergeSavedRegs_postCall r200 hsJt hs2) rfl fun rOut pa2 sa2 hsOut hpa2 hsa2 =>
        Reaches.mono_pre (by dsimp only [MdpCur]; rw [← hcomb_seg]; sep_frame)
          (hk rOut pa2 sa2 hsOut (by omega) (by omega))

private theorem ss_step_rchains_at_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre)
    (rest : List (BitVec 8)) {post : BitVec 64 → SepProp} :
    ∀ (chs acc : List ProtoChainData) (curPtr : BitVec 64) (pa sa : Nat)
      (r : MachineRegs) (Frame : SepProp),
      (∀ ch ∈ chs, (encodeChainRaw ch).length ≤ 2 ^ 24) →
      (∀ ch ∈ chs, ProtoChainSmall64Bounded ch) → acc.length + chs.length ≤ 64 →
      (encodeChainList chs ++ rest).length < 2 ^ 62 →
      mallocPhysCost 72 + chainListDecodePhys pops chs + chs.length * pops.callPhys ≤ pa →
      mallocSlotsCost 72 + chainListDecodeSlots pops chs + chs.length * pops.callSlots ≤ sa →
      MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf r →
      (∀ (rOut : MachineRegs) (pa' sa' : Nat),
        MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf rOut →
        pa - (chainListDecodePhys pops chs + chs.length * pops.callPhys) ≤ pa' →
        sa - (chainListDecodeSlots pops chs + chs.length * pops.callSlots) ≤ sa' →
        Reaches onExit (mdpPc pl 0x20e8#64)
          (ctx ∗ regsOwn rOut ∗ StackBelow ep.base.spF ep.base.rem ∗
            ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
            VecProtoChainOwn m.Block (ep.base.spF + 0x978#64) .full (acc ++ chs) ∗
            ptsToUninit (ep.base.spF + 0xa90#64) 104 ∗ ptsToUninit (ep.base.spF + 0xbf0#64) 104 ∗
            MdpCur ep.base.spF (curPtr + BitVec.ofNat 64 (encodeChainList chs).length) rest ∗
            ptsTo (curPtr + BitVec.ofNat 64 (encodeChainList chs).length) ep.base.dq rest ∗
            m.Heap pa' sa' ∗ (ptsTo curPtr ep.base.dq (encodeChainList chs) ∗ Frame)) post) →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn r ∗ StackBelow ep.base.spF ep.base.rem ∗
          ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
          VecProtoChainOwn m.Block (ep.base.spF + 0x978#64) .full acc ∗
          ptsToUninit (ep.base.spF + 0xa90#64) 104 ∗ ptsToUninit (ep.base.spF + 0xbf0#64) 104 ∗
          MdpCur ep.base.spF curPtr (encodeChainList chs ++ rest) ∗
          ptsTo curPtr ep.base.dq (encodeChainList chs ++ rest) ∗ m.Heap pa sa ∗ Frame) post
  | [], acc, curPtr, pa, sa, r, Frame, _, _, _, _, _, _, hs, hk => by
    simp only [encodeChainList, chainListDecodePhys, chainListDecodeSlots,
      List.nil_append, List.append_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.sub_zero] at hk ⊢
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hk
    exact Reaches.mono_pre (by rw [ptsTo_nil curPtr ep.base.dq]; sep_frame)
      (hk r pa sa hs (Nat.le_refl _) (Nat.le_refl _))
  | ch :: chs, acc, curPtr, pa, sa, r, Frame, hb24, hmk, h64, hlen62, hpa, hsa, hs, hk => by
    let seg := encodeDelimited 0x3a#8 (encodeChainRaw ch); let tail := encodeChainList chs
    have hlist_eq : encodeChainList (ch :: chs) ++ rest = seg ++ (tail ++ rest) := by
      dsimp [encodeChainList, seg, tail]; rw [List.append_assoc]
    simp only [List.length_cons, chainListDecodePhys, chainListDecodeSlots] at h64 hpa hsa
    have hmul_p : (chs.length + 1) * pops.callPhys = pops.callPhys + chs.length * pops.callPhys := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    have hmul_s : (chs.length + 1) * pops.callSlots = pops.callSlots + chs.length * pops.callSlots := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
    rw [hlist_eq] at hlen62 ⊢
    refine reaches_cursor_bd (by dsimp only [MdpCur]; sep_frame; exact Entails.rfl) fun _ _ _ => ?_
    refine Reaches.mono_pre (by dsimp only [MdpCur]; sep_frame) <|
      ss_step_one_rchain_at_20e8 ep ch acc (tail ++ rest) curPtr pa sa r Frame post
        (hb24 ch List.mem_cons_self) (hmk ch List.mem_cons_self) (by omega) hlen62
        (by omega) (by omega) hs fun r1 pa1 sa1 hs1 hpa1 hsa1 => ?_
    refine ss_step_rchains_at_20e8 ep rest chs (acc ++ [ch]) (curPtr + BitVec.ofNat 64 seg.length)
      pa1 sa1 r1 (ptsTo curPtr ep.base.dq seg ∗ Frame)
      (fun c hm => hb24 c (List.mem_cons_of_mem ch hm))
      (fun c hm => hmk c (List.mem_cons_of_mem ch hm)) (by simp; omega)
      (by dsimp only [seg, tail] at hlen62; simp only [List.length_append] at hlen62 ⊢; omega)
      (by omega) (by omega) hs1 fun r2 pa2 sa2 hs2 hpa2 hsa2 => ?_
    have hptr_eq : (curPtr + BitVec.ofNat 64 seg.length) + BitVec.ofNat 64 tail.length =
        curPtr + BitVec.ofNat 64 (encodeChainList (ch :: chs)).length := by
      have hl : (encodeChainList (ch :: chs)).length = seg.length + tail.length := by
        dsimp [encodeChainList, seg, tail]; simp
      rw [hl]; exact bv_add_ofNat_assoc curPtr seg.length tail.length
        (by simp [List.length_append] at hlen62; omega)
    have hcomb : (ptsTo curPtr ep.base.dq seg ∗ ptsTo (curPtr + BitVec.ofNat 64 seg.length) ep.base.dq tail) =
        ptsTo curPtr ep.base.dq (encodeChainList (ch :: chs)) := by
      dsimp [encodeChainList, seg, tail]
      exact (ptsTo_append (addr := curPtr) (dq := ep.base.dq) (bs1 := seg) (bs2 := tail)
        (by simp [List.length_append] at hlen62; omega)).symm
    refine Reaches.mono_pre ?_ (hk r2 pa2 sa2 hs2
      (by simp only [chainListDecodePhys, List.length_cons, hmul_p]; omega)
      (by simp only [chainListDecodeSlots, List.length_cons, hmul_s]; omega))
    rw [show encodeChainList chs = tail from rfl, hptr_eq, show (acc ++ [ch]) ++ chs = acc ++ (ch :: chs) by simp,
      ← hcomb]; sep_frame

/-! ## 4. Exit & `5 × 320`-Byte `memcpy` Bounce (`+0x20e8 -> +0x25ac -> +0x1f20 -> +0x1f6c`) -/

private def MdpExitRegs (rb0 : MachineRegs) (a : MdpArgs) (prevBuf : BitVec 64)
    (r : MachineRegs) : Prop :=
  let spF := rb0.sp - 0xce0#64
  r.sp = spF ∧ r.x21 = spF + 0xa90#64 ∧ r.x19 = a.futPtr ∧ r.x20 = a.pollSretPtr ∧
  r.x24 = spF + 0x930#64 ∧ r.x25 = 0#64 ∧ r.x26 = prevBuf ∧ r.x28 = 1#64 ∧
  r.x29 = spF + 0xc80#64 ∧ SimdV10To15Eq rb0 r

private theorem ofNat64_add_small_ne_zero {n k : Nat} (hn : n < 2 ^ 63) (hk1 : 1 ≤ k) (hk2 : k ≤ 2) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 k ≠ 0#64 := by
  intro hz; have ht := congrArg BitVec.toNat hz
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2 ^ 64), Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : n + k < 2 ^ 64)] at ht
  simp at ht; omega

private theorem u32_quad_ptsTo_eq (p : BitVec 64) (w0 w1 w2 w3 : BitVec 32) :
    (ptsToU32 p .full w0 ∗ ptsToU32 (p + 4#64) .full w1 ∗
      ptsToU32 (p + 8#64) .full w2 ∗ ptsToU32 (p + 12#64) .full w3) =
    ptsTo p .full (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3) := by
  dsimp only [ptsToU32]
  have h1 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes32 w0) (bs2 := leBytes32 w1) (by simp)).symm
  rw [show (leBytes32 w0).length = 4 by simp] at h1
  have h2 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes32 w0 ++ leBytes32 w1) (bs2 := leBytes32 w2) (by simp)).symm
  rw [show (leBytes32 w0 ++ leBytes32 w1).length = 8 by simp] at h2
  have h3 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := (leBytes32 w0 ++ leBytes32 w1) ++ leBytes32 w2) (bs2 := leBytes32 w3) (by simp)).symm
  rw [show ((leBytes32 w0 ++ leBytes32 w1) ++ leBytes32 w2).length = 12 by simp] at h3
  rw [← sepConj_assoc, h1, ← sepConj_assoc, h2, h3]

private theorem simd_after_call {r0 r1 r2 r3 : MachineRegs}
    (h01 : SimdV10To15Eq r0 r1) (h23 : CalleeSavedPreserved r2 r3)
    (h12 : SimdV10To15Eq r1 r2 := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    SimdV10To15Eq r0 r3 :=
  simdV10To15Eq_step
    ⟨h12.1.trans h01.1, h12.2.1.trans h01.2.1, h12.2.2.1.trans h01.2.2.1,
     h12.2.2.2.1.trans h01.2.2.2.1, h12.2.2.2.2.1.trans h01.2.2.2.2.1,
     h12.2.2.2.2.2.trans h01.2.2.2.2.2⟩ h23

private abbrev MdpExitState {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (spF : BitVec 64) (rem : Nat)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32) : SepProp :=
  StackBelow spF rem ∗ ptsToU32 (spF + 0xa8#64) .full msgVer32 ∗
  ptsToUninit (spF + 0x560#64) 320 ∗ ptsToUninit (spF + 0x6a0#64) 320 ∗
  ptsToUninit (spF + 0x7e0#64) 320 ∗ ptsToU64 (spF + 0x920#64) .full 0#64 ∗
  ptsToUninit (spF + 0x928#64) 8 ∗ SessionStructureOwn m.Block (spF + 0x930#64) .full old_sd ∗
  ptsToUninit (spF + 0xbe8#64) 8

private theorem merge_tail320 (spF : BitVec 64) (old_sd : ProtoSessionData) (mid304 : List (BitVec 8))
    (hmid : mid304.length = 304) :
    let u32s16 := leBytes32 4#32 ++ leBytes32 old_sd.previousCounter ++
      leBytes32 old_sd.remoteRegistrationId ++ leBytes32 old_sd.localRegistrationId
    (mid304 ++ u32s16).length = 320 ∧
    (ptsToU32 (spF + 0xa78#64) .full 4#32 ∗ ptsToU32 (spF + 0xa7c#64) .full old_sd.previousCounter ∗
      ptsToU32 (spF + 0xa80#64) .full old_sd.remoteRegistrationId ∗
      ptsToU32 (spF + 0xa84#64) .full old_sd.localRegistrationId) =
      ptsTo (spF + 0xa78#64) .full u32s16 ∧
    (ptsTo (spF + 0x948#64) .full mid304 ∗ ptsTo (spF + 0xa78#64) .full u32s16) =
      ptsTo (spF + 0x948#64) .full (mid304 ++ u32s16) := by
  intro u32s16
  have hu32 := u32_quad_ptsTo_eq (spF + 0xa78#64)
    4#32 old_sd.previousCounter old_sd.remoteRegistrationId old_sd.localRegistrationId
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu32
  have hm := (ptsTo_append (addr := spF + 0x948#64) (dq := .full) (bs1 := mid304) (bs2 := u32s16)
    (by dsimp [u32s16]; simp [hmid])).symm
  rw [hmid, show (spF + 0x948#64) + 304#64 = spF + 0xa78#64 by bv_omega] at hm
  exact ⟨by dsimp [u32s16]; simp [hmid], hu32, hm⟩

private theorem mdp_bounce_1f20_to_1f6c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (old_sd : ProtoSessionData) (msgVer32 : BitVec 32)
    (endPtr ikBuf : BitVec 64) (ikCap : Nat) (mid304 : List (BitVec 8))
    (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hver4 : old_sd.sessionVersion = 4#32) (hver_eq : msgVer32 = 4#32)
    (hmid_len : mid304.length = 304)
    (hik_le : old_sd.localIdentityPublic.length ≤ ikCap) (hik63 : ikCap < 2 ^ 63)
    (hik_ne : ikBuf ≠ 0#64) (hik_bd : ikBuf.toNat + ikCap ≤ 2 ^ 64)
    (hex : MdpExitRegs e.rb0 e.a e.prevBuf r)
    (hx27 : r.x27 = BitVec.ofNat 64 ikCap) (hx22 : r.x22 = ikBuf)
    (hx23 : r.x23 = BitVec.ofNat 64 old_sd.localIdentityPublic.length)
    (hk : ∀ rOut : MachineRegs, MdpExitRegs e.rb0 e.a e.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x1f6c#64)
        (ctx ∗ regsOwn rOut ∗ MdpExitState m e.spF e.rem old_sd msgVer32 ∗ Frame) post) :
    let u32s16 := leBytes32 4#32 ++ leBytes32 old_sd.previousCounter ++
      leBytes32 old_sd.remoteRegistrationId ++ leBytes32 old_sd.localRegistrationId
    Reaches onExit (mdpPc pl 0x1f20#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF e.rem ∗ ptsToU32 (e.spF + 0xa8#64) .full msgVer32 ∗
        ptsTo (e.spF + 0x560#64) .full (mid304 ++ u32s16) ∗
        ptsToUninit (e.spF + 0x6a0#64) 320 ∗ ptsToUninit (e.spF + 0x7e0#64) 320 ∗
        ptsToUninit (e.spF + 0x948#64) 320 ∗ ptsToU64 (e.spF + 0x920#64) .full endPtr ∗
        ptsToU64 (e.spF + 0x928#64) .full 0#64 ∗ ptsToU64 (e.spF + 0xbe8#64) .full (e.spF + 0x920#64) ∗
        ptsToU64 (e.spF + 0x930#64) .full (BitVec.ofNat 64 ikCap) ∗ ptsToU64 (e.spF + 0x938#64) .full ikBuf ∗
        ptsToU64 (e.spF + 0x940#64) .full (BitVec.ofNat 64 old_sd.localIdentityPublic.length) ∗
        (if ikCap = 0 then emp
         else ptsTo ikBuf .full old_sd.localIdentityPublic ∗
           ptsToUninit (ikBuf + BitVec.ofNat 64 old_sd.localIdentityPublic.length)
             (ikCap - old_sd.localIdentityPublic.length) ∗ m.Block ikBuf ikCap) ∗
        (ptsTo (e.spF + 0x948#64) .full mid304 -∗
          SessionMid304Own m.Block (e.spF + 0x948#64) .full old_sd) ∗ Frame) post := by
  intro u32s16; let tail320 := mid304 ++ u32s16
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have h930_bd : (e.spF + 0x930#64).toNat + 344 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have h930_24 : (e.spF + 0x930#64).toNat + 24 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hb_948 : (e.spF + 0x948#64).toNat + 320 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hb_7e0 : (e.spF + 0x7e0#64).toNat + 320 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hb_560 : (e.spF + 0x560#64).toNat + 320 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  obtain ⟨h320_len, hu32_quad, hmerge320⟩ := merge_tail320 e.spF old_sd mid304 hmid_len
  refine reaches_with_wsMdp wsMdpWin_1f20 0x1f20 0 e.hpl.no_veneers e.hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun hsubF hvenF => ?_
  have _ := hsubF; have _ := hvenF wsMdpWin_1f20.id 0x0c; have _ := hvenF wsMdpWin_1f20.id 0x20
  obtain ⟨hsp_r, hx21_r, hx19_r, hx20_r, hx24_r, hx25_r, hx26_r, hx28_r, hx29_r, hsimd⟩ := hex
  have hr : r = { r with
      sp := e.spF, x22 := ikBuf, x23 := BitVec.ofNat 64 old_sd.localIdentityPublic.length,
      x24 := e.spF + 0x930#64, x25 := 0#64, x27 := BitVec.ofNat 64 ikCap } := by
    cases r; dsimp [MdpPrevEnv.spF] at hsp_r hx22 hx23 hx24_r hx25_r hx27
    subst hsp_r hx22 hx23 hx24_r hx25_r hx27; rfl
  rw [hr]; dsimp only [MdpPrevEnv.spF]; sym_steps 3
  sym_call (liftMdpSymOk wsMdpWin_1f20 0x1f20 (ws_memcpy_uninit_ok .full tail320 e.hpl hrt_ctx))
  have hcs4 : CalleeSavedPreserved _ _ := ‹_›; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (e.spF + 0x560#64) 320 (by sep_frame; exact Entails.rfl) h320_len ?_
  sym_steps 4
  sym_call (liftMdpSymOk wsMdpWin_1f20 0x1f20 (ws_memcpy_uninit_ok .full tail320 e.hpl hrt_ctx))
  have hcs5 : CalleeSavedPreserved _ _ := ‹_›; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (e.spF + 0x7e0#64) 320 (by sep_frame; exact Entails.rfl) h320_len ?_
  sep_rw [Entails.of_eq hmerge320.symm]; sep_rw [Entails.of_eq hu32_quad.symm]
  dsimp only [ptsToU32]; sym_steps 9; sym_branch hbne_ver
  · exfalso; simp only [bne_iff_ne, ne_eq] at hbne_ver; exact hbne_ver hver_eq.symm
  sym_bind_regs rOut
  refine reaches_exit_sub pl ctx 0x1f6c#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  refine reaches_forget_ptsTo (e.spF + 0x928#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  refine reaches_forget_ptsTo (e.spF + 0xbe8#64) 8 (by sep_frame; exact Entails.rfl) rfl ?_
  have hpack_ik :
      (ptsTo (e.spF + 0x930#64) .full (leBytes64 (BitVec.ofNat 64 ikCap)) ∗
        ptsTo (e.spF + 0x938#64) .full (leBytes64 ikBuf) ∗
        ptsTo (e.spF + 0x940#64) .full (leBytes64 (BitVec.ofNat 64 old_sd.localIdentityPublic.length)) ∗
        (if ikCap = 0 then emp
         else ptsTo ikBuf .full old_sd.localIdentityPublic ∗
           ptsToUninit (ikBuf + BitVec.ofNat 64 old_sd.localIdentityPublic.length)
             (ikCap - old_sd.localIdentityPublic.length) ∗ m.Block ikBuf ikCap)) ⊢
      RustVecU8Own m.Block (e.spF + 0x930#64) .full old_sd.localIdentityPublic := by
    unfold RustVecU8Own; dsimp only [ptsToU64]
    refine Entails.trans ?_ (sepExists_intro _ ikCap)
    refine Entails.trans ?_ (sepExists_intro _ ikBuf)
    simp only [BitVec.add_assoc, BitVec.reduceAdd, ↓reduceIte]
    exact pure_sepConj_intro_left ⟨h930_24, hik_le, hik63, hik_ne, hik_bd⟩ Entails.rfl
  sep_rw [hpack_ik]
  sep_rw [sepImp_mp (ptsTo (e.spF + 0x948#64) .full mid304)
    (SessionMid304Own m.Block (e.spF + 0x948#64) .full old_sd)]
  have hss := pack_sessionStructureOwn (block := m.Block) h930_bd hver4
  dsimp only [MdpPrevEnv.spF] at hss; simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU32] at hss
  sep_rw [hss]
  refine Reaches.mono_pre (by dsimp only [MdpExitState, ptsToU32, ptsToU64]; sep_frame)
    (hk rOut ⟨rfl, hx21_r, hx19_r, hx20_r, rfl, rfl, hx26_r, hx28_r, hx29_r,
      simdV10To15Eq_upd (simd_after_call (simd_after_call hsimd hcs4) hcs5)⟩)

private theorem mdp_exit_and_bounce_at_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (old_sd : ProtoSessionData) (msgVer32 : BitVec 32)
    (endPtr : BitVec 64) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hver4 : old_sd.sessionVersion = 4#32) (hver_eq : msgVer32 = 4#32)
    (hs : MdpMergeSavedRegs e.rb0 e.a e.prevBuf r)
    (hk : ∀ rOut : MachineRegs, MdpExitRegs e.rb0 e.a e.prevBuf rOut →
      Reaches onExit (mdpPc pl 0x1f6c#64)
        (ctx ∗ regsOwn rOut ∗ MdpExitState m e.spF e.rem old_sd msgVer32 ∗ Frame) post) :
    Reaches onExit (mdpPc pl 0x20e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF e.rem ∗ ptsToU32 (e.spF + 0xa8#64) .full msgVer32 ∗
        ptsToUninit (e.spF + 0x560#64) 320 ∗ ptsToUninit (e.spF + 0x6a0#64) 320 ∗
        ptsToUninit (e.spF + 0x7e0#64) 320 ∗
        MdpCur e.spF endPtr [] ∗
        RustVecU8Own m.Block (e.spF + 0x930#64) .full old_sd.localIdentityPublic ∗
        SessionMid304Own m.Block (e.spF + 0x948#64) .full old_sd ∗
        ptsToU32 (e.spF + 0xa78#64) .full 4#32 ∗ ptsToU32 (e.spF + 0xa7c#64) .full old_sd.previousCounter ∗
        ptsToU32 (e.spF + 0xa80#64) .full old_sd.remoteRegistrationId ∗
        ptsToU32 (e.spF + 0xa84#64) .full old_sd.localRegistrationId ∗ Frame) post := by
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have h948_bd : (e.spF + 0x948#64).toNat + 304 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  dsimp only [MdpCur]; sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x4c e.hpl.no_veneers e.hctx (by decide)
    (by decide) (by sep_frame; exact Entails.rfl) fun hsubM _ => ?_
  have _ := hsubM; have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr0 : r = { r with sp := e.spF, x29 := e.spF + 0xc80#64 } := by
    cases r; dsimp [MdpPrevEnv.spF] at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr0]; dsimp only [MdpPrevEnv.spF, List.length_nil]; sym_steps 3; sym_bind_regs r25ac
  refine reaches_exit_sub pl ctx 0x25ac#64 ?_
  sym_open_inv [RustVecU8Own] as ⟨ikCap, ikBuf, h930_24, hik_le, hik63, hik_ne, hik_bd⟩
  sep_rw [reloc_sessionMid304 m.Block .full old_sd (e.spF + 0x948#64) (e.spF + 0x948#64) h948_bd]
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun mid304 => ?_
  refine reaches_sep_pure_left fun hmid_len => ?_
  let u32s16 := leBytes32 4#32 ++ leBytes32 old_sd.previousCounter ++
    leBytes32 old_sd.remoteRegistrationId ++ leBytes32 old_sd.localRegistrationId
  let tail320 := mid304 ++ u32s16
  obtain ⟨h320_len, hu32_quad, hmerge320⟩ := merge_tail320 e.spF old_sd mid304 hmid_len
  sep_rw [Entails.of_eq hu32_quad]; sep_rw [Entails.of_eq hmerge320]
  refine reaches_with_wsMdp wsMdpWin_25ac 0x25ac 0 e.hpl.no_veneers e.hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun hsubE hvenE => ?_
  have _ := hsubE; have _ := hvenE wsMdpWin_25ac.id 0x1c
  have _ := hvenE wsMdpWin_25ac.id 0x34; have _ := hvenE wsMdpWin_25ac.id 0x44
  have hx24_r := hs.2.2.2.2.2.1
  have hr25ac : r25ac = { r25ac with sp := e.spF, x24 := e.spF + 0x930#64 } := by
    cases r; dsimp only [r25ac, MdpPrevEnv.spF] at hx24_r ⊢; rw [hx24_r]
  rw [hr25ac]; dsimp only [MdpPrevEnv.spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 7
  have hb_948 : (e.spF + 0x948#64).toNat + 320 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hb_7e0 : (e.spF + 0x7e0#64).toNat + 320 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hb_6a0 : (e.spF + 0x6a0#64).toNat + 320 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hb_560 : (e.spF + 0x560#64).toNat + 320 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  sym_call (liftMdpSymOk wsMdpWin_25ac 0x25ac (ws_memcpy_uninit_ok .full tail320 e.hpl hrt_ctx))
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (e.spF + 0x948#64) 320 (by sep_frame; exact Entails.rfl) h320_len ?_
  sym_steps 1; sym_branch hcmn1
  · exfalso; exact ofNat64_add_small_ne_zero hik63 (k := 1) (by decide) (by decide) (eq_of_beq hcmn1)
  sym_steps 3
  sym_call (liftMdpSymOk wsMdpWin_25ac 0x25ac (ws_memcpy_uninit_ok .full tail320 e.hpl hrt_ctx))
  have hcs2 : CalleeSavedPreserved _ _ := ‹_›; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (e.spF + 0x7e0#64) 320 (by sep_frame; exact Entails.rfl) h320_len ?_
  sym_steps 3
  sym_call (liftMdpSymOk wsMdpWin_25ac 0x25ac (ws_memcpy_uninit_ok .full tail320 e.hpl hrt_ctx))
  have hcs3 : CalleeSavedPreserved _ _ := ‹_›; sym_open_inv as ⟨_⟩
  refine reaches_forget_ptsTo (e.spF + 0x6a0#64) 320 (by sep_frame; exact Entails.rfl) h320_len ?_
  sym_steps 1; sym_branch hcmn2
  swap
  · exfalso; simp only [bne_eq_false_iff_eq] at hcmn2
    exact ofNat64_add_small_ne_zero hik63 (k := 2) (by decide) (by decide) hcmn2
  sym_bind_regs r1f20
  refine reaches_exit_sub pl ctx 0x1f20#64 (hpc := by rw [shiftAtomPl_atomAddr_self]; bv_omega) ?_
  have hex : MdpExitRegs e.rb0 e.a e.prevBuf r1f20 :=
    ⟨rfl, rfl, hs.2.1, hs.2.2.1, rfl, hs.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.1,
     hs.2.2.2.2.2.2.2.2.2.1, rfl,
     simdV10To15Eq_upd
       (simd_after_call (simd_after_call (simd_after_call hs.2.2.2.2.2.2.2.2.2.2.2 hcs1) hcs2) hcs3)⟩
  refine Reaches.mono_pre (by simp only [↓reduceIte]; sep_frame) <|
    mdp_bounce_1f20_to_1f6c e hrt_ctx old_sd msgVer32 endPtr ikBuf ikCap mid304 r1f20 Frame post
      hver4 hver_eq hmid_len hik_le hik63 hik_ne hik_bd hex rfl rfl rfl hk

/-! ## 5. Full 11-Field Archived `SessionStructure` Decode (`+0x20f4 -> +0x1f6c`) -/

private theorem encodeSessionStructure_split {old_sd : ProtoSessionData}
    (hver4 : old_sd.sessionVersion = 4#32)
    (hppk : old_sd.pendingPreKey = none) (hpk : old_sd.pendingKyberPreKey = none) :
    encodeSessionStructure old_sd =
      encodeProto3U32 0x08#8 4#32 ++ (encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic ++
        (encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic ++ (encodeProto3Bytes 0x22#8 old_sd.rootKey ++
          (encodeProto3U32 0x28#8 old_sd.previousCounter ++ (encodeOptChain old_sd.senderChain ++
            (encodeChainList old_sd.receiverChains ++ (encodeProto3U32 0x50#8 old_sd.remoteRegistrationId ++
              (encodeProto3U32 0x58#8 old_sd.localRegistrationId ++
                (encodeProto3Bytes 0x6a#8 old_sd.aliceBaseKey ++
                  (encodeProto3Bytes 0x7a#8 old_sd.pqRatchetState ++ [])))))))))) := by
  unfold encodeSessionStructure LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingPreKey
    LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0.encodeOptPendingKyber
  rw [hver4, hppk, hpk]; simp only [List.append_assoc, List.append_nil]

attribute [local irreducible] encodeProto3U32 encodeProto3Bytes encodeOptChain encodeChainList

private theorem mdp_prep_empty_slots {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (old_sd : ProtoSessionData) (pc spF : BitVec 64)
    (Frame : SepProp) (post : BitVec 64 → SepProp) (hf_bd : spF.toNat + 0xc80 ≤ 2 ^ 64)
    (hppk : old_sd.pendingPreKey = none) (hpk : old_sd.pendingKyberPreKey = none)
    (hk : Reaches onExit pc
      (EmptyVecU8At spF 0x930#64 ∗ EmptyVecU8At spF 0x948#64 ∗ EmptyVecU8At spF 0x960#64 ∗
        VecProtoChainOwn m.Block (spF + 0x978#64) .full [] ∗
        EmptyVecU8At spF 0x990#64 ∗ EmptyVecU8At spF 0x9a8#64 ∗
        ptsToU64 (spF + 0x9c0#64) .full vecNoneNicheWord ∗ ptsToUninit (spF + 0x9c8#64) 96 ∗
        OptPendingPreKeyOwn m.Block (spF + 0xa28#64) .full old_sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (spF + 0xa58#64) .full old_sd.pendingKyberPreKey ∗
        ptsToU32 (spF + 0xa78#64) .full 0#32 ∗ ptsToU32 (spF + 0xa7c#64) .full 0#32 ∗
        ptsToU32 (spF + 0xa80#64) .full 0#32 ∗ ptsToU32 (spF + 0xa84#64) .full 0#32 ∗ Frame) post) :
    Reaches onExit pc (MdpEmptySessionSlotsOwn spF ∗ Frame) post := by
  dsimp only [MdpEmptySessionSlotsOwn]; dsimp only [EmptyVecU8At] at hk
  simp only [BitVec.reduceAdd] at hk
  have h978_24 : (spF + 0x978#64).toNat + 24 ≤ 2 ^ 64 := by bv_omega
  have ha28_48 : (spF + 0xa28#64).toNat + 48 ≤ 2 ^ 64 := by bv_omega
  have ha58_32 : (spF + 0xa58#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have hpack_rc := pack_empty_vec_chain (block := m.Block) (hdrPtr := spF + 0x978#64) (bufPtr := 8#64)
    h978_24 (by decide) (by decide)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_rc; sep_rw [hpack_rc]
  refine reaches_mat_uninit (spF + 0xa30#64) 40 (by sep_frame; exact Entails.rfl) fun tailPpk htPpk => ?_
  refine reaches_mat_uninit (spF + 0xa60#64) 24 (by sep_frame; exact Entails.rfl) fun tailPk htPk => ?_
  have hpack_ppk : (ptsToU64 (spF + 0xa28#64) .full vecNoneNicheWord ∗ ptsTo (spF + 0xa30#64) .full tailPpk) ⊢
      OptPendingPreKeyOwn m.Block (spF + 0xa28#64) .full old_sd.pendingPreKey := by
    rw [hppk]; unfold OptPendingPreKeyOwn; refine Entails.trans ?_ (sepExists_intro _ tailPpk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha28_48 ⊢
    exact pure_sepConj_intro_left ⟨ha28_48, htPpk⟩ Entails.rfl
  have hpack_pk : (ptsToU64 (spF + 0xa58#64) .full vecNoneNicheWord ∗ ptsTo (spF + 0xa60#64) .full tailPk) ⊢
      OptPendingKyberOwn m.Block (spF + 0xa58#64) .full old_sd.pendingKyberPreKey := by
    rw [hpk]; unfold OptPendingKyberOwn; refine Entails.trans ?_ (sepExists_intro _ tailPk)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ha58_32 ⊢
    exact pure_sepConj_intro_left ⟨ha58_32, htPk⟩ Entails.rfl
  sep_rw [hpack_ppk]; sep_rw [hpack_pk]; exact Reaches.mono_pre (by sep_frame) hk

private theorem tail_lt_pow62 {f t : List (BitVec 8)} (h : (f ++ t).length < 2 ^ 62) :
    t.length < 2 ^ 62 := by rw [List.length_append] at h; omega

private theorem recomb_ptsTo_cons {p : BitVec 64} {dq : Dfrac} {f t : List (BitVec 8)}
    (hd : p.toNat + (f.length + t.length) ≤ 2 ^ 64) :
    (p + BitVec.ofNat 64 f.length).toNat + t.length ≤ 2 ^ 64 ∧
      (ptsTo p dq f ∗ ptsTo (p + BitVec.ofNat 64 f.length) dq t) = ptsTo p dq (f ++ t) := by
  have h1 : (BitVec.ofNat 64 f.length).toNat ≤ f.length := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
  have h2 : (p + BitVec.ofNat 64 f.length).toNat ≤ p.toNat + (BitVec.ofNat 64 f.length).toNat := by
    rw [BitVec.toNat_add]; exact Nat.mod_le _ _
  exact ⟨by omega, (ptsTo_append (addr := p) (dq := dq) (bs1 := f) (bs2 := t) (by omega)).symm⟩

private theorem recomb_ptsTo_11 (p0 : BitVec 64) (dq : Dfrac)
    (f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : List (BitVec 8))
    (hd : p0.toNat +
      (f1 ++ (f2 ++ (f3 ++ (f4 ++ (f5 ++ (f6 ++ (f7 ++ (f8 ++ (f9 ++ (f10 ++ (f11 ++ []))))))))))).length ≤ 2 ^ 64) :
    let p1 := p0 + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
    let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
    let p5 := p4 + BitVec.ofNat 64 f5.length; let p6 := p5 + BitVec.ofNat 64 f6.length
    let p7 := p6 + BitVec.ofNat 64 f7.length; let p8 := p7 + BitVec.ofNat 64 f8.length
    let p9 := p8 + BitVec.ofNat 64 f9.length; let p10 := p9 + BitVec.ofNat 64 f10.length
    (ptsTo p0 dq f1 ∗ ptsTo p1 dq f2 ∗ ptsTo p2 dq f3 ∗ ptsTo p3 dq f4 ∗
      ptsTo p4 dq f5 ∗ ptsTo p5 dq f6 ∗ ptsTo p6 dq f7 ∗ ptsTo p7 dq f8 ∗
      ptsTo p8 dq f9 ∗ ptsTo p9 dq f10 ∗ ptsTo p10 dq f11) =
    ptsTo p0 dq (f1 ++ (f2 ++ (f3 ++ (f4 ++ (f5 ++ (f6 ++ (f7 ++ (f8 ++ (f9 ++ (f10 ++ (f11 ++ []))))))))))) := by
  intro p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  rw [List.length_append] at hd; obtain ⟨hd, c1⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c2⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c3⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c4⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c5⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c6⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c7⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c8⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨hd, c9⟩ := recomb_ptsTo_cons (dq := dq) hd
  rw [List.length_append] at hd; obtain ⟨_, c10⟩ := recomb_ptsTo_cons (dq := dq) hd
  have c11 : ptsTo p10 dq f11 = ptsTo p10 dq (f11 ++ []) := by rw [List.append_nil]
  dsimp only [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10] at c11 ⊢
  rw [c11, c10, c9, c8, c7, c6, c5, c4, c3, c2, c1]

private abbrev ssPrefix6Bytes (old_sd : ProtoSessionData) (tail : List (BitVec 8)) : List (BitVec 8) :=
  encodeProto3U32 0x08#8 4#32 ++ (encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic ++
    (encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic ++ (encodeProto3Bytes 0x22#8 old_sd.rootKey ++
    (encodeProto3U32 0x28#8 old_sd.previousCounter ++ (encodeOptChain old_sd.senderChain ++ tail)))))

private theorem mdp_decode_fields_1_to_6 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps} {abortPre : SepProp}
    (ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre)
    (old_sd : ProtoSessionData) (tail : List (BitVec 8)) (dataPtr : BitVec 64)
    (pa sa : Nat) (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hb_ik : old_sd.localIdentityPublic.length ≤ 2 ^ 24)
    (hb_rik : old_sd.remoteIdentityPublic.length ≤ 2 ^ 24)
    (hb_rk : old_sd.rootKey.length ≤ 2 ^ 24)
    (hb_sc : ∀ ch, old_sd.senderChain = some ch → (encodeChainRaw ch).length ≤ 2 ^ 24)
    (hsc_b : ∀ ch, old_sd.senderChain = some ch → ProtoChainSmall64Bounded ch)
    (hl1 : (ssPrefix6Bytes old_sd tail).length < 2 ^ 62)
    (hpa : mallocPhysCost 72 + proto3BytesDecodePhys old_sd.localIdentityPublic +
      proto3BytesDecodePhys old_sd.remoteIdentityPublic + proto3BytesDecodePhys old_sd.rootKey +
      optChainDecodePhys pops old_sd.senderChain ≤ pa)
    (hsa : mallocSlotsCost 72 + proto3BytesDecodeSlots old_sd.localIdentityPublic +
      proto3BytesDecodeSlots old_sd.remoteIdentityPublic + proto3BytesDecodeSlots old_sd.rootKey +
      optChainDecodeSlots pops old_sd.senderChain ≤ sa)
    (hs : MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf r)
    (hk : ∀ (r6 : MachineRegs) (pa6 sa6 : Nat),
      let f1 := encodeProto3U32 0x08#8 4#32; let f2 := encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic
      let f3 := encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic; let f4 := encodeProto3Bytes 0x22#8 old_sd.rootKey
      let f5 := encodeProto3U32 0x28#8 old_sd.previousCounter; let f6 := encodeOptChain old_sd.senderChain
      let p1 := dataPtr + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
      let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
      let p5 := p4 + BitVec.ofNat 64 f5.length; let p6 := p5 + BitVec.ofNat 64 f6.length
      MdpMergeSavedRegs ep.base.rb0 ep.base.a ep.base.prevBuf r6 →
      pa - (proto3BytesDecodePhys old_sd.localIdentityPublic + proto3BytesDecodePhys old_sd.remoteIdentityPublic +
        proto3BytesDecodePhys old_sd.rootKey + optChainDecodePhys pops old_sd.senderChain) ≤ pa6 →
      sa - (proto3BytesDecodeSlots old_sd.localIdentityPublic + proto3BytesDecodeSlots old_sd.remoteIdentityPublic +
        proto3BytesDecodeSlots old_sd.rootKey + optChainDecodeSlots pops old_sd.senderChain) ≤ sa6 →
      Reaches onExit (mdpPc pl 0x20e8#64)
        (ctx ∗ regsOwn r6 ∗ StackBelow ep.base.spF ep.base.rem ∗
          ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
          RustVecU8Own m.Block (ep.base.spF + 0x930#64) .full old_sd.localIdentityPublic ∗
          RustVecU8Own m.Block (ep.base.spF + 0x948#64) .full old_sd.remoteIdentityPublic ∗
          RustVecU8Own m.Block (ep.base.spF + 0x960#64) .full old_sd.rootKey ∗
          OptProtoChainOwn m.Block (ep.base.spF + 0x9c0#64) .full old_sd.senderChain ∗
          ptsToU32 (ep.base.spF + 0xa78#64) .full 4#32 ∗ ptsToU32 (ep.base.spF + 0xa7c#64) .full old_sd.previousCounter ∗
          MdpCur ep.base.spF p6 tail ∗ ptsTo p6 ep.base.dq tail ∗ m.Heap pa6 sa6 ∗
          (ptsTo p5 ep.base.dq f6 ∗ ptsTo p4 ep.base.dq f5 ∗ ptsTo p3 ep.base.dq f4 ∗
            ptsTo p2 ep.base.dq f3 ∗ ptsTo p1 ep.base.dq f2 ∗ ptsTo dataPtr ep.base.dq f1 ∗ Frame)) post) :
    Reaches onExit (mdpPc pl 0x20f4#64)
      (ctx ∗ regsOwn r ∗ StackBelow ep.base.spF ep.base.rem ∗ ptsToU128 (ep.base.spF + 0xc0#64) .full cst16Off20Val ∗
        EmptyVecU8At ep.base.spF 0x930#64 ∗ EmptyVecU8At ep.base.spF 0x948#64 ∗ EmptyVecU8At ep.base.spF 0x960#64 ∗
        ptsToU64 (ep.base.spF + 0x9c0#64) .full vecNoneNicheWord ∗
        ptsToUninit (ep.base.spF + 0x9c8#64) 96 ∗ ptsToU32 (ep.base.spF + 0xa78#64) .full 0#32 ∗
        ptsToU32 (ep.base.spF + 0xa7c#64) .full 0#32 ∗
        MdpCur ep.base.spF dataPtr (ssPrefix6Bytes old_sd tail) ∗
        ptsTo dataPtr ep.base.dq (ssPrefix6Bytes old_sd tail) ∗ m.Heap pa sa ∗ Frame) post := by
  dsimp only [ssPrefix6Bytes] at hl1 ⊢
  let f1 := encodeProto3U32 0x08#8 4#32; let f2 := encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic
  let f3 := encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic; let f4 := encodeProto3Bytes 0x22#8 old_sd.rootKey
  let f5 := encodeProto3U32 0x28#8 old_sd.previousCounter
  let p1 := dataPtr + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
  let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
  let p5 := p4 + BitVec.ofNat 64 f5.length
  let t1 := f2 ++ (f3 ++ (f4 ++ (f5 ++ (encodeOptChain old_sd.senderChain ++ tail))))
  have hl2 := tail_lt_pow62 hl1; have hl3 := tail_lt_pow62 hl2; have hl4 := tail_lt_pow62 hl3
  have hl5 := tail_lt_pow62 hl4; have hl6 := tail_lt_pow62 hl5
  have hf1_eq : f1 ++ t1 = 0x08#8 :: (encodeVarint ((4#32 : BitVec 32).zeroExtend 64) ++ t1) := by
    unfold f1 t1 f2 f3 f4 f5 encodeProto3U32; rfl
  change (f1 ++ t1).length < 2 ^ 62 at hl1
  have hl1' := hl1; rw [hf1_eq] at hl1 ⊢
  refine Reaches.mono_pre (by dsimp only [MdpCur]; sep_frame; exact Entails.rfl) <|
    mdp_step_tag_from_20f4 ep.base SsU32Tag.ver.spec dataPtr
      (encodeVarint ((4#32 : BitVec 32).zeroExtend 64) ++ t1) pa sa r _ post
      hl1 (by omega) (by omega) hs fun rJt hsJt hx0Jt _ => ?_
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff, SsU32Tag.spec, MdpCur]; sep_frame; exact Entails.rfl) <|
    ss_u32_at_jt ep.base .ver 4#32 dataPtr t1 pa sa rJt _ post (by decide) hl1'
      (by omega) (by omega) hsJt hx0Jt fun r1 hs1 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff, SsU32Tag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_bytes_at_20e8 ep .localIk old_sd.localIdentityPublic _ p1 pa sa r1 _ post hb_ik
      hl2 (by omega) (by omega) hs1 fun r2 hs2 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_bytes_at_20e8 ep .remoteIk old_sd.remoteIdentityPublic _ p2 _ _ r2 _ post hb_rik
      hl3 (by omega) (by omega) hs2 fun r3 hs3 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_bytes_at_20e8 ep .rootKey old_sd.rootKey _ p3 _ _ r3 _ post hb_rk
      hl4 (by omega) (by omega) hs3 fun r4 hs4 => ?_
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff, SsBytesTag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_u32_at_20e8 ep.base .prevCtr old_sd.previousCounter p4 _ _ _ r4 _ post
      hl5 (by omega) (by omega) hs4 fun r5 hs5 => ?_
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff]; sep_frame; exact Entails.rfl) <|
    ss_step_opt_chain_at_20e8 ep old_sd.senderChain tail p5 _ _ r5 _ post hb_sc hsc_b
      hl6 (by omega) (by omega) hs5 fun r6 pa6 sa6 hs6 hpa6 hsa6 =>
        Reaches.mono_pre (by sep_frame) (hk r6 pa6 sa6 hs6 (by omega) (by omega))

/-- Decodes a full canonical `encodeSessionStructure old_sd` (`old_sd.sessionVersion = 4#32`,
`SessionStructureArchiveBounded old_sd`, `msgVer32 = 4#32`) from `+0x20f4` through `+0x1f6c`. -/
theorem mdp_decode_old_session_at_20f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {F : ShaCompress} {K : MlKem}
    (m : MallocngIface onExit pl) (hpool : HandshakeSmallPool onExit pl ctx m) (pops : CliProtocolModelOps) (a : MdpArgs)
    (old_sd : ProtoSessionData) (msgVer32 : BitVec 32) (prevBuf dataPtr : BitVec 64) (dq : Dfrac)
    (rem pa sa : Nat) (rb0 r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat) (hrem : 240 + chainMergeSubStack m pops ≤ rem)
    (hver4 : old_sd.sessionVersion = 4#32) (harch : SessionStructureArchiveBounded old_sd) (hver_eq : msgVer32 = 4#32)
    (hpa : sessionDecodePhys pops old_sd ≤ pa) (hsa : sessionDecodeSlots pops old_sd ≤ sa)
    (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) (hrt : RuntimeSatisfiesModule pl)
    (hwire : ProtocolExtWire onExit pl ctx m) {abortPre : SepProp} (pext : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hslow : ∀ p s d dqO dqD b pa sa, AbiCallOk onExit (pl.symAddr decodeVarintSlowSym) ctx
      (decodeVarintSlowCallSpec (96 + m.mallocStackNeed) p s d dqO dqD b
        (⌜mallocPhysCost 72 ≤ pa ∧ mallocSlotsCost 72 ≤ sa⌝ ∗ m.Heap pa sa)
        (fun k bp => ProstDecodeErrorInnerOwn m.Block bp k 0 [] ∗
          m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72))))
    (hs : MdpMergeSavedRegs rb0 a prevBuf r)
    (hk : ∀ (rOut : MachineRegs) (pa' sa' : Nat),
      rOut.sp = rb0.sp - 0xce0#64 → rOut.x21 = (rb0.sp - 0xce0#64) + 0xa90#64 →
      rOut.x19 = a.futPtr → rOut.x20 = a.pollSretPtr → rOut.x24 = (rb0.sp - 0xce0#64) + 0x930#64 →
      rOut.x25 = 0#64 → rOut.x26 = prevBuf → rOut.x28 = 1#64 → rOut.x29 = (rb0.sp - 0xce0#64) + 0xc80#64 →
      SimdV10To15Eq rb0 rOut →
      pa - sessionDecodePhys pops old_sd ≤ pa' → sa - sessionDecodeSlots pops old_sd ≤ sa' →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x1f6c#64)
        (ctx ∗ regsOwn rOut ∗ StackBelow (rb0.sp - 0xce0#64) rem ∗
          ptsToU128 ((rb0.sp - 0xce0#64) + 0xc0#64) .full cst16Off20Val ∗
          ptsToU32 ((rb0.sp - 0xce0#64) + 0xa8#64) .full msgVer32 ∗
          ptsToUninit ((rb0.sp - 0xce0#64) + 0x560#64) 320 ∗ ptsToUninit ((rb0.sp - 0xce0#64) + 0x6a0#64) 320 ∗
          ptsToUninit ((rb0.sp - 0xce0#64) + 0x7e0#64) 320 ∗
          ptsToU64 ((rb0.sp - 0xce0#64) + 0x920#64) .full 0#64 ∗
          ptsToUninit ((rb0.sp - 0xce0#64) + 0x928#64) 8 ∗
          SessionStructureOwn m.Block ((rb0.sp - 0xce0#64) + 0x930#64) .full old_sd ∗
          ptsToUninit ((rb0.sp - 0xce0#64) + 0xa90#64) 104 ∗ ptsToUninit ((rb0.sp - 0xce0#64) + 0xbe8#64) 8 ∗
          ptsToUninit ((rb0.sp - 0xce0#64) + 0xbf0#64) 104 ∗
          ptsTo dataPtr dq (encodeSessionStructure old_sd) ∗ m.Heap pa' sa' ∗ Frame) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20f4#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToU128 (spF + 0xc0#64) .full cst16Off20Val ∗
        ptsToU32 (spF + 0xa8#64) .full msgVer32 ∗
        ptsToUninit (spF + 0x560#64) 320 ∗ ptsToUninit (spF + 0x6a0#64) 320 ∗ ptsToUninit (spF + 0x7e0#64) 320 ∗
        MdpEmptySessionSlotsOwn spF ∗ ptsToUninit (spF + 0xa90#64) 104 ∗ ptsToUninit (spF + 0xbf0#64) 104 ∗
        CliProstBufCursorOwn (spF + 0xbe8#64) (spF + 0x920#64) dataPtr (encodeSessionStructure old_sd) ∗
        ptsTo dataPtr dq (encodeSessionStructure old_sd) ∗ m.Heap pa sa ∗ Frame) post := by
  intro spF
  let ep : MdpPrevPoolEnv (ctx := ctx) (F := F) (K := K) m pops abortPre :=
    ⟨⟨a, prevBuf, dq, rem, rb0, hsp0, hf_le, hrem, hpl, hctx, hwire, hslow⟩,
     hpool, hrt_ctx, hm, hrt, pext⟩
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hdata_bd => ?_
  obtain ⟨hb_ik, hb_rik, hb_rk, hb_sc, hb_rc, hb_abk, hb_pq⟩ := sessionArchive_field_bounds harch
  obtain ⟨hppk, hpk, _, _, _, _, _, hrc5, hsc_b, hrc_b, htot21⟩ := harch
  have htot24 : (encodeSessionStructure old_sd).length ≤ 2 ^ 24 := Nat.le_trans htot21 (by decide)
  have hrc64 : old_sd.receiverChains.length ≤ 64 := Nat.le_trans hrc5 (by decide)
  dsimp only [sessionDecodePhys, sessionDecodeSlots] at hpa hsa
  refine Reaches.mono_pre (by sep_frame; with_reducible exact Entails.rfl) <|
    mdp_prep_empty_slots m old_sd _ spF _ post (by dsimp only [spF]; bv_omega) hppk hpk ?_
  let f1 := encodeProto3U32 0x08#8 4#32; let f2 := encodeProto3Bytes 0x12#8 old_sd.localIdentityPublic
  let f3 := encodeProto3Bytes 0x1a#8 old_sd.remoteIdentityPublic; let f4 := encodeProto3Bytes 0x22#8 old_sd.rootKey
  let f5 := encodeProto3U32 0x28#8 old_sd.previousCounter; let f6 := encodeOptChain old_sd.senderChain
  let f7 := encodeChainList old_sd.receiverChains; let f8 := encodeProto3U32 0x50#8 old_sd.remoteRegistrationId
  let f9 := encodeProto3U32 0x58#8 old_sd.localRegistrationId; let f10 := encodeProto3Bytes 0x6a#8 old_sd.aliceBaseKey
  let f11 := encodeProto3Bytes 0x7a#8 old_sd.pqRatchetState
  let t11 : List (BitVec 8) := []
  let t10 := f11 ++ t11; let t9 := f10 ++ t10; let t8 := f9 ++ t9; let t7 := f8 ++ t8
  let t6 := f7 ++ t7; let t5 := f6 ++ t6; let t4 := f5 ++ t5
  let t3 := f4 ++ t4; let t2 := f3 ++ t3; let t1 := f2 ++ t2
  have henc_eq : encodeSessionStructure old_sd = f1 ++ t1 := encodeSessionStructure_split hver4 hppk hpk
  have hl1 : (f1 ++ t1).length < 2 ^ 62 := henc_eq ▸ Nat.lt_of_le_of_lt htot24 (by decide)
  have hl7 : (f7 ++ t7).length < 2 ^ 62 :=
    tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 (tail_lt_pow62 hl1)))))
  have hl8 : (f8 ++ t8).length < 2 ^ 62 := tail_lt_pow62 hl7
  have hl9 : (f9 ++ t9).length < 2 ^ 62 := tail_lt_pow62 hl8
  have hl10 : (f10 ++ t10).length < 2 ^ 62 := tail_lt_pow62 hl9
  have hl11 : (f11 ++ t11).length < 2 ^ 62 := tail_lt_pow62 hl10
  let p1 := dataPtr + BitVec.ofNat 64 f1.length; let p2 := p1 + BitVec.ofNat 64 f2.length
  let p3 := p2 + BitVec.ofNat 64 f3.length; let p4 := p3 + BitVec.ofNat 64 f4.length
  let p5 := p4 + BitVec.ofNat 64 f5.length; let p6 := p5 + BitVec.ofNat 64 f6.length
  let p7 := p6 + BitVec.ofNat 64 f7.length; let p8 := p7 + BitVec.ofNat 64 f8.length
  let p9 := p8 + BitVec.ofNat 64 f9.length; let p10 := p9 + BitVec.ofNat 64 f10.length
  let p11 := p10 + BitVec.ofNat 64 f11.length
  have hrecomb_pts :
      (ptsTo dataPtr dq f1 ∗ ptsTo p1 dq f2 ∗ ptsTo p2 dq f3 ∗ ptsTo p3 dq f4 ∗
        ptsTo p4 dq f5 ∗ ptsTo p5 dq f6 ∗ ptsTo p6 dq f7 ∗ ptsTo p7 dq f8 ∗
        ptsTo p8 dq f9 ∗ ptsTo p9 dq f10 ∗ ptsTo p10 dq f11) =
      ptsTo dataPtr dq (encodeSessionStructure old_sd) := by
    rw [henc_eq]; exact recomb_ptsTo_11 dataPtr dq f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
      (by rwa [henc_eq] at hdata_bd)
  clear hdata_bd htot24; rw [henc_eq]
  refine Reaches.mono_pre (by dsimp only [spF, ep, MdpPrevEnv.spF, MdpCur, ssPrefix6Bytes]; sep_frame; with_reducible exact Entails.rfl) <|
    mdp_decode_fields_1_to_6 ep old_sd t6 dataPtr pa sa r _ post
      hb_ik hb_rik hb_rk hb_sc (fun ch hch => (hsc_b ch hch).1) hl1 (by omega) (by omega) hs
      fun r6 pa6 sa6 hs6 hpa6 hsa6 => ?_
  clear hb_ik hb_rik hb_rk hl1
  refine Reaches.mono_pre (by sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_rchains_at_20e8 ep t7 old_sd.receiverChains [] p6 pa6 sa6 r6 _
      hb_rc hrc_b (by rw [List.length_nil, Nat.zero_add]; exact hrc64) hl7
      (by omega) (by omega) hs6 fun r7 pa7 sa7 hs7 hpa7 hsa7 => ?_
  rw [List.nil_append]
  have hp72_7 : mallocPhysCost 72 ≤ pa7 := by omega
  have hs72_7 : mallocSlotsCost 72 ≤ sa7 := by omega
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_u32_at_20e8 ep.base .remReg old_sd.remoteRegistrationId p7 t8 pa7 sa7 r7 _ post
      hl8 hp72_7 hs72_7 hs7 fun r8 hs8 => ?_
  refine Reaches.mono_pre (by dsimp only [SsU32Tag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_u32_at_20e8 ep.base .locReg old_sd.localRegistrationId p8 t9 pa7 sa7 r8 _ post
      hl9 hp72_7 hs72_7 hs8 fun r9 hs9 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff, SsU32Tag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_bytes_at_20e8 ep .aliceBk old_sd.aliceBaseKey t10 p9 pa7 sa7 r9 _ post
      hb_abk hl10 (by omega) (by omega) hs9 fun r10 hs10 => ?_
  refine Reaches.mono_pre (by dsimp only [SsBytesTag.spOff]; sep_frame; with_reducible exact Entails.rfl) <|
    ss_step_bytes_at_20e8 ep .pqState old_sd.pqRatchetState t11 p10 _ _ r10 _ post
      hb_pq hl11 (by omega) (by omega) hs10 fun r11 hs11 => ?_
  dsimp only [t11]; simp only [ptsTo_nil]
  have hpack_mid :
      (RustVecU8Own m.Block (spF + 0x948#64) .full old_sd.remoteIdentityPublic ∗
        RustVecU8Own m.Block (spF + 0x960#64) .full old_sd.rootKey ∗
        VecProtoChainOwn m.Block (spF + 0x978#64) .full old_sd.receiverChains ∗
        RustVecU8Own m.Block (spF + 0x990#64) .full old_sd.aliceBaseKey ∗
        RustVecU8Own m.Block (spF + 0x9a8#64) .full old_sd.pqRatchetState ∗
        OptProtoChainOwn m.Block (spF + 0x9c0#64) .full old_sd.senderChain ∗
        OptPendingPreKeyOwn m.Block (spF + 0xa28#64) .full old_sd.pendingPreKey ∗
        OptPendingKyberOwn m.Block (spF + 0xa58#64) .full old_sd.pendingKyberPreKey) ⊢
      SessionMid304Own m.Block (spF + 0x948#64) .full old_sd := by
    dsimp only [SessionMid304Own]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl
  sep_rw [hpack_mid]
  refine Reaches.mono_pre (by sep_frame; with_reducible exact Entails.rfl) <|
    mdp_exit_and_bounce_at_20e8 ep.base hrt_ctx old_sd msgVer32 p11 r11 _ post
      hver4 hver_eq hs11 fun rOut hex => ?_
  obtain ⟨hsp_o, hx21_o, hx19_o, hx20_o, hx24_o, hx25_o, hx26_o, hx28_o, hx29_o, hsimd_o⟩ := hex
  let paEnd := pa7 - proto3BytesDecodePhys old_sd.aliceBaseKey - proto3BytesDecodePhys old_sd.pqRatchetState
  let saEnd := sa7 - proto3BytesDecodeSlots old_sd.aliceBaseKey - proto3BytesDecodeSlots old_sd.pqRatchetState
  refine Reaches.mono_pre ?_
    (hk rOut paEnd saEnd hsp_o hx21_o hx19_o hx20_o hx24_o hx25_o hx26_o hx28_o hx29_o hsimd_o
      (by dsimp only [paEnd, sessionDecodePhys]; omega)
      (by dsimp only [saEnd, sessionDecodeSlots]; omega))
  dsimp only [paEnd, saEnd, MdpExitState]; rw [← hrecomb_pts]; sep_frame

end BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2
