/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Protocol.Placement
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.ParseProstVarint1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d

/-!
# `Historical/WeakState` Archived-Session Saved Regs & Tag Dispatch (`WeakStatePrev2a`)

Ports `MdpMergeSavedRegs` (`spF := rb0.sp - 0xce0#64`, `x21 = spF + 0x930#64`,
`x27 = spF + 0xa90#64`, `x29 = spF + 0xc80#64`), `MdpPrevEnv`, `MdpTagSpec`,
and tag-dispatch lemmas (`mdp_step_tag_from_20f4` / `mdp_step_tag_from_20e8`)
to `WeakState`'s `-0x60`-shifted `wsMdpWin_209c` sub-atom without `CliHrmLoadedCtx`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a

open Arm64 AtomSep AtomSep.ObjLink VerifiedLibraries.Mallocng
  VerifiedLibraries.Mallocng.Pure LibsignalBinary.Proofs.Protocol.DefsLayout
  LibsignalBinary.Proofs.Protocol.DefsSpecsWire
  LibsignalBinary.Proofs.Cli.ExtDepsProtocol
  LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
  LibsignalBinary.Proofs.Cli.HandshakeBase
  LibsignalBinary.Proofs.Cli.HandshakeClone0
  LibsignalBinary.Proofs.Cli.ParseProstVarint1
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey2a
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev0
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1c
  LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyPrev1d
  BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
  BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
  BugInjection.Proofs.Computational.Tier1a.WeakStatePrev1b
open Arm64.Process (ProcessOutcome)

attribute [local simp]
  handshakeDecodeVarintSomeSpec_frameX16 handshakeDecodeVarintSomeSpec_frameX30

/-- Callee-saved register bundle preserved across `WeakState`'s `+0x20e8`
`SessionStructure` merge loop. -/
def MdpMergeSavedRegs (rb0 : MachineRegs) (a : MdpArgs) (prevBuf : BitVec 64)
    (r : MachineRegs) : Prop :=
  let spF := rb0.sp - 0xce0#64
  r.sp = spF ∧
  r.x19 = a.futPtr ∧
  r.x20 = a.pollSretPtr ∧
  True ∧
  r.x27 = spF + 0xa90#64 ∧
  r.x24 = spF + 0x930#64 ∧
  r.x25 = 0#64 ∧
  r.x26 = prevBuf ∧
  r.x21 = spF + 0x930#64 ∧
  r.x28 = 1#64 ∧
  r.x29 = spF + 0xc80#64 ∧
  SimdV10To15Eq rb0 r

private theorem resolve3 {α : Type _} {x y z t : α}
    (h : x = y ∨ x = z ∨ x = t) (hy : y = t) (hz : z = t) : x = t := by
  rcases h with rfl | rfl | h <;> assumption

abbrev MdpRegEq3 (rb0 : MachineRegs) (a : MdpArgs) (prevBuf : BitVec 64)
    (r1 r2 r : MachineRegs) : Prop :=
  let spF := rb0.sp - 0xce0#64
  (r.sp = r1.sp ∨ r.sp = r2.sp ∨ r.sp = spF) ∧
  (r.x19 = r1.x19 ∨ r.x19 = r2.x19 ∨ r.x19 = a.futPtr) ∧
  (r.x20 = r1.x20 ∨ r.x20 = r2.x20 ∨ r.x20 = a.pollSretPtr) ∧
  (r.x27 = r1.x27 ∨ r.x27 = r2.x27 ∨ r.x27 = spF + 0xa90#64) ∧
  (r.x24 = r1.x24 ∨ r.x24 = r2.x24 ∨ r.x24 = spF + 0x930#64) ∧
  (r.x25 = r1.x25 ∨ r.x25 = r2.x25 ∨ r.x25 = 0#64) ∧
  (r.x26 = r1.x26 ∨ r.x26 = r2.x26 ∨ r.x26 = prevBuf) ∧
  (r.x21 = r1.x21 ∨ r.x21 = r2.x21 ∨ r.x21 = spF + 0x930#64) ∧
  (r.x28 = r1.x28 ∨ r.x28 = r2.x28 ∨ r.x28 = 1#64) ∧
  (r.x29 = r1.x29 ∨ r.x29 = r2.x29 ∨ r.x29 = spF + 0xc80#64) ∧
  r.simd.v10 = r1.simd.v10 ∧ r.simd.v11 = r1.simd.v11 ∧ r.simd.v12 = r1.simd.v12 ∧
  r.simd.v13 = r1.simd.v13 ∧ r.simd.v14 = r1.simd.v14 ∧ r.simd.v15 = r1.simd.v15

theorem mdpMergeSavedRegs_call2 {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {r0 rPre rCall rPost : MachineRegs}
    (hs0 : MdpMergeSavedRegs rb0 a prevBuf r0) (hs : MdpMergeSavedRegs rb0 a prevBuf rPre)
    (hcs : CalleeSavedPreserved rCall rPost)
    (h : MdpRegEq3 rb0 a prevBuf rPre r0 rCall := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact .inl (by with_reducible rfl) | exact .inr (.inl (by with_reducible rfl))
              | exact .inr (.inr (by with_reducible rfl)) | with_reducible rfl) :
    MdpMergeSavedRegs rb0 a prevBuf rPost := by
  obtain ⟨hsp, hx19, hx20, hx27, hx24, hx25, hx26, hx21, hx28, hx29, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨hcs.sp_eq.trans (resolve3 hsp hs.1 hs0.1),
   hcs.x19_eq.trans (resolve3 hx19 hs.2.1 hs0.2.1),
   hcs.x20_eq.trans (resolve3 hx20 hs.2.2.1 hs0.2.2.1), trivial,
   hcs.x27_eq.trans (resolve3 hx27 hs.2.2.2.2.1 hs0.2.2.2.2.1),
   hcs.x24_eq.trans (resolve3 hx24 hs.2.2.2.2.2.1 hs0.2.2.2.2.2.1),
   hcs.x25_eq.trans (resolve3 hx25 hs.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.1),
   hcs.x26_eq.trans (resolve3 hx26 hs.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.1),
   hcs.x21_eq.trans (resolve3 hx21 hs.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.1),
   hcs.x28_eq.trans (resolve3 hx28 hs.2.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.2.1),
   hcs.x29_eq.trans (resolve3 hx29 hs.2.2.2.2.2.2.2.2.2.2.1 hs0.2.2.2.2.2.2.2.2.2.2.1),
   simdV10To15Eq_step hs.2.2.2.2.2.2.2.2.2.2.2 hcs h10 h11 h12 h13 h14 h15⟩

theorem mdpMergeSavedRegs_postCall {rb0 : MachineRegs} {a : MdpArgs} {prevBuf : BitVec 64}
    {rPre rPost : MachineRegs} (rOut : MachineRegs)
    (hs : MdpMergeSavedRegs rb0 a prevBuf rPre) (hcall : MdpMergeSavedRegs rb0 a prevBuf rPost)
    (h : MdpRegEq3 rb0 a prevBuf rPost rPre rOut := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        first | exact .inl (by with_reducible rfl) | exact .inr (.inl (by with_reducible rfl))
              | exact .inr (.inr (by with_reducible rfl)) | with_reducible rfl) :
    MdpMergeSavedRegs rb0 a prevBuf rOut := by
  obtain ⟨hsp, hx19, hx20, hx27, hx24, hx25, hx26, hx21, hx28, hx29, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨resolve3 hsp hcall.1 hs.1, resolve3 hx19 hcall.2.1 hs.2.1,
   resolve3 hx20 hcall.2.2.1 hs.2.2.1, trivial,
   resolve3 hx27 hcall.2.2.2.2.1 hs.2.2.2.2.1, resolve3 hx24 hcall.2.2.2.2.2.1 hs.2.2.2.2.2.1,
   resolve3 hx25 hcall.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.1,
   resolve3 hx26 hcall.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.1,
   resolve3 hx21 hcall.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.1,
   resolve3 hx28 hcall.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.1,
   resolve3 hx29 hcall.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1,
   simdV10To15Eq_upd hcall.2.2.2.2.2.2.2.2.2.2.2 h10 h11 h12 h13 h14 h15⟩

/-- Shared context bundle for `WeakState`'s archived `SessionStructure` merge loop. -/
structure MdpPrevEnv {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (pops : CliProtocolModelOps) where
  (a : MdpArgs) (prevBuf : BitVec 64) (dq : Dfrac) (rem : Nat) (rb0 : MachineRegs)
  (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3312 ≤ rb0.sp.toNat)
  (hrem : 240 + chainMergeSubStack m pops ≤ rem)
  (hpl : WeakStatePlacement pl) (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
  (hwire : ProtocolExtWire onExit pl ctx m) (hslow : SlowVarintDep ctx m)

abbrev MdpPrevEnv.spF {onExit pl ctx} [SepPersistent ctx]
    {m : MallocngIface onExit pl} {pops : CliProtocolModelOps}
    (e : MdpPrevEnv (ctx := ctx) m pops) : BitVec 64 := e.rb0.sp - 0xce0#64


/-- Static 1-byte protobuf tag & jump-table dispatch descriptor for `wsMdpWin_209c`. -/
structure MdpTagSpec where
  (tagByte : BitVec 8) (tagVal wireVal : BitVec 64) (idx targetLocalOff : Nat)
  (htag_lt : tagByte.toNat < 128 := by decide)
  (htag_ze : tagByte.zeroExtend 64 = tagVal := by rfl)
  (hwire_eq : tagVal &&& 7#64 = wireVal := by rfl)
  (hwire_lt : wireVal < 6#64 := by decide)
  (hfn_nz : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) ≠ 0#32 := by decide)
  (hidx_eq : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 tagVal) >>> 3) - 1#32).zeroExtend 64 =
    BitVec.ofNat 64 idx := by decide)
  (hidx_le : idx ≤ 14 := by decide)
  (hjt_pc : ∀ jtStart : BitVec 64,
    (jtStart + 0xa8#64) + ((messageDecryptPrekeyJtAtom.bytes.getD idx 0#8).zeroExtend 64 <<< 2) =
      jtStart + BitVec.ofNat 64 targetLocalOff := by
    intro base; rw [BitVec.add_assoc]; apply congrArg (base + ·); decide)

private theorem mdp_dispatch_tag_at_20fc {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops) (ts : MdpTagSpec)
    (r1 : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hs1 : MdpMergeSavedRegs e.rb0 e.a e.prevBuf r1) (hx0 : r1.x0 = 0#64) (hx1 : r1.x1 = ts.tagVal)
    (hk : ∀ rJt : MachineRegs, MdpMergeSavedRegs e.rb0 e.a e.prevBuf rJt → rJt.x0 = ts.wireVal → rJt.x22 = ts.tagVal →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + (BitVec.ofNat 64 (0x209c + ts.targetLocalOff)))
        (ctx ∗ regsOwn rJt ∗ Frame) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20fc#64) (ctx ∗ regsOwn r1 ∗ Frame) post := by
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x60 e.hpl.no_veneers e.hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub
  refine reaches_with_ws_jt_sub e.hctx ts.idx ts.hidx_le (AtomSep.sepConj_elim_right _ _) ?_
  intro plSub
  have hr1 : r1 = { r1 with x0 := 0#64, x1 := ts.tagVal } := by
    cases r1; dsimp at hx0 hx1; subst hx0 hx1; rfl
  rw [hr1]
  have hhi32 : ts.tagVal >>> 32 = 0#64 := by
    rw [← ts.htag_ze]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_setWidth_of_le (by decide)]
    have := ts.htag_lt; change ts.tagByte.toNat / 2 ^ 32 = 0; omega
  sym_steps; sym_branch hb1
  · exfalso; revert hb1; simp [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, hhi32]
  sym_steps; sym_branch hb2
  · exfalso; have hge : 6#64 ≤ ts.wireVal := by simpa [ts.hwire_eq] using hb2
    have := ts.hwire_lt; exact (by bv_omega : ¬ (6#64 ≤ ts.wireVal)) hge
  have hsw : ∀ v : BitVec 32, BitVec.setWidth 32 (BitVec.setWidth 64 v) = v :=
    fun v => BitVec.eq_of_toNat_eq (by simp)
  sym_steps; sym_branch hb3
  · exfalso
    simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte,
      hsw, beq_iff_eq] at hb3
    exact ts.hfn_nz hb3
  sym_steps 1
  simp only [show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true from rfl, ↓reduceIte, hsw]
  rw [show BitVec.truncate 32 1#64 = 1#32 from rfl, ts.hidx_eq]
  sym_steps 1; sym_branch hb4
  · exfalso
    have hgt14 : 14#32 < BitVec.truncate 32 (BitVec.ofNat 64 ts.idx) := by simpa using hb4
    have := ts.hidx_le
    rw [BitVec.lt_def, show (14#32 : BitVec 32).toNat = 14 from rfl, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ts.idx < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : ts.idx < 2 ^ 32)] at hgt14
    omega
  sym_steps to 0xa4; sym_step
  rw [ts.hjt_pc (plSub.atomAddr wsMdpWin_209c.id)]; sym_bind_regs rJt
  refine reaches_exit_sub pl ctx (BitVec.ofNat 64 (0x209c + ts.targetLocalOff))
    (hpc := by
      dsimp only [plSub]; rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]
      exact congrArg (pl.atomAddr messageDecryptPrekeyClosureAtom.id + ·)
        (BitVec.ofNat_add 0x209c ts.targetLocalOff).symm) ?_
  exact Reaches.mono_pre (by sep_frame)
    (hk rJt (mdpMergeSavedRegs_postCall rJt hs1 hs1) (by dsimp [rJt]; exact ts.hwire_eq) rfl)

/-- Steps `+0x20f4..+0x2140` inside `wsMdpWin_209c`, decoding `ts.tagByte` and dispatching
through `messageDecryptPrekeyJtAtom[ts.idx]`. -/
theorem mdp_step_tag_from_20f4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops) (ts : MdpTagSpec)
    (curPtr : BitVec 64) (afterTag : List (BitVec 8)) (pa sa : Nat)
    (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hlen62 : (ts.tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa) (hs : MdpMergeSavedRegs e.rb0 e.a e.prevBuf r)
    (hk : ∀ rJt : MachineRegs, MdpMergeSavedRegs e.rb0 e.a e.prevBuf rJt → rJt.x0 = ts.wireVal → rJt.x22 = ts.tagVal →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + (BitVec.ofNat 64 (0x209c + ts.targetLocalOff)))
        (ctx ∗ regsOwn rJt ∗ StackBelow e.spF e.rem ∗ CliProstBufCursorOwn (e.spF + 0xbe8#64) (e.spF + 0x920#64) (curPtr + 1#64) afterTag ∗
          ptsTo (curPtr + 1#64) e.dq afterTag ∗ m.Heap pa sa ∗
          (ptsTo curPtr e.dq [ts.tagByte] ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20f4#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF e.rem ∗ CliProstBufCursorOwn (e.spF + 0xbe8#64) (e.spF + 0x920#64) curPtr (ts.tagByte :: afterTag) ∗
        ptsTo curPtr e.dq (ts.tagByte :: afterTag) ∗ m.Heap pa sa ∗ Frame) post := by
  have hspF_al : e.spF.toNat % 16 = 0 := by have := e.hsp0; have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  have hdec_st := (chainMergeSubStack_bounds m pops).1; have hrem := e.hrem
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun _ _ hcur_bd => ?_
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x58 e.hpl.no_veneers e.hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun hsub hven => ?_
  have _ := hsub; have _ := hven wsMdpWin_209c.id 0x5c
  have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with sp := e.spF, x29 := e.spF + 0xc80#64 } := by
    cases r; dsimp [MdpPrevEnv.spF] at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; dsimp only [MdpPrevEnv.spF]; sym_steps
  rw [show ((e.rb0.sp - 0xce0#64) + 0xc80#64) - 152#64 = (e.rb0.sp - 0xce0#64) + 0xbe8#64 by bv_omega]
  have hd_tag : CryptoVerification.LibsignalProtoCodec.decodeVarint (ts.tagByte :: afterTag) =
      some (ts.tagVal, afterTag) := by rw [← ts.htag_ze]; exact decodeVarint_tag_byte ts.htag_lt afterTag
  have hlen_c0 : afterTag.length + 1 < 2 ^ 64 := by simp at hlen62; omega
  sym_call (liftMdpAtomOk wsMdpWin_209c 0x209c
    (ws_handshake_decode_varint_some_ok m (e.spF + 0xbe8#64) (e.spF + 0x920#64) curPtr e.dq
      (ts.tagByte :: afterTag) afterTag ts.tagVal pa sa e.hpl e.hctx e.hwire
      (e.hslow (e.spF + 0xbe8#64) (e.spF + 0x920#64) curPtr .full e.dq (ts.tagByte :: afterTag) pa sa)))
  have hcs1 : CalleeSavedPreserved _ _ := ‹_›
  have hs1 := mdpMergeSavedRegs_call2 hs hs hcs1
  sym_open_inv as ⟨hx0_1, hx1_1⟩
  rw [show afterTag.length + 1 - afterTag.length = 1 by omega, show BitVec.ofNat 64 1 = 1#64 from rfl]
  have hsplit1 : ptsTo curPtr e.dq (ts.tagByte :: afterTag) =
      (ptsTo curPtr e.dq [ts.tagByte] ∗ ptsTo (curPtr + 1#64) e.dq afterTag) := by
    simpa using ptsTo_append (addr := curPtr) (dq := e.dq) (bs1 := [ts.tagByte]) (bs2 := afterTag)
      (by simp at hcur_bd ⊢; omega)
  rw [hsplit1, hx0_1, hx1_1]; sym_bind_regs r60
  refine reaches_exit_sub pl ctx 0x20fc#64 ?_
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
    (mdp_dispatch_tag_at_20fc e ts r60 _ post (mdpMergeSavedRegs_postCall r60 hs hs1) rfl rfl
      fun rJt hsJt hx0Jt hx22Jt => Reaches.mono_pre (by sep_frame) (hk rJt hsJt hx0Jt hx22Jt))

/-- Steps `+0x20e8..+0x20f4` (checking `afterTag.length + 1 ≠ 0`) and invokes `mdp_step_tag_from_20f4`. -/
theorem mdp_step_tag_from_20e8 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {pops : CliProtocolModelOps} (e : MdpPrevEnv (ctx := ctx) m pops) (ts : MdpTagSpec)
    (curPtr : BitVec 64) (afterTag : List (BitVec 8)) (pa sa : Nat)
    (r : MachineRegs) (Frame : SepProp) (post : BitVec 64 → SepProp)
    (hlen62 : (ts.tagByte :: afterTag).length < 2 ^ 62)
    (hp72 : mallocPhysCost 72 ≤ pa) (hs72 : mallocSlotsCost 72 ≤ sa) (hs : MdpMergeSavedRegs e.rb0 e.a e.prevBuf r)
    (hk : ∀ rJt : MachineRegs, MdpMergeSavedRegs e.rb0 e.a e.prevBuf rJt → rJt.x0 = ts.wireVal → rJt.x22 = ts.tagVal →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + (BitVec.ofNat 64 (0x209c + ts.targetLocalOff)))
        (ctx ∗ regsOwn rJt ∗ StackBelow e.spF e.rem ∗ CliProstBufCursorOwn (e.spF + 0xbe8#64) (e.spF + 0x920#64) (curPtr + 1#64) afterTag ∗
          ptsTo (curPtr + 1#64) e.dq afterTag ∗ m.Heap pa sa ∗
          (ptsTo curPtr e.dq [ts.tagByte] ∗ Frame)) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x20e8#64)
      (ctx ∗ regsOwn r ∗ StackBelow e.spF e.rem ∗ CliProstBufCursorOwn (e.spF + 0xbe8#64) (e.spF + 0x920#64) curPtr (ts.tagByte :: afterTag) ∗
        ptsTo curPtr e.dq (ts.tagByte :: afterTag) ∗ m.Heap pa sa ∗ Frame) post := by
  have hspF_bd : e.spF.toNat + 0xc80 ≤ 2 ^ 64 := by have := e.hf_le; dsimp [MdpPrevEnv.spF]; bv_omega
  refine reaches_cursor_bd (by sep_frame; exact Entails.rfl) fun hbpp hsl hcur_bd => ?_
  refine reaches_with_wsMdp wsMdpWin_209c 0x209c 0x4c e.hpl.no_veneers e.hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun hsub _ => ?_
  have _ := hsub; have hsp_r := hs.1; have hx29_r := hs.2.2.2.2.2.2.2.2.2.2.1
  have hr_eq : r = { r with sp := e.spF, x29 := e.spF + 0xc80#64 } := by
    cases r; dsimp [MdpPrevEnv.spF] at hsp_r hx29_r; subst hsp_r hx29_r; rfl
  rw [hr_eq]; sym_open_inv [CliProstBufCursorOwn] as ⟨_, _, _⟩
  dsimp only [MdpPrevEnv.spF]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  sym_steps 3; sym_branch hcbz
  · exfalso; have h0 := (ofNat64_eq_zero_iff (by simp at hlen62 ⊢; omega)).mp hcbz; simp at h0
  sym_bind_regs r54; refine reaches_exit_sub pl ctx 0x20f4#64 ?_
  have hpack_c :
      (ptsToU64 (e.spF + 0xbe8#64) .full (e.spF + 0x920#64) ∗
        ptsToU64 (e.spF + 0x920#64) .full curPtr ∗
        ptsToU64 (e.spF + 0x928#64) .full (BitVec.ofNat 64 (ts.tagByte :: afterTag).length)) ⊢
      CliProstBufCursorOwn (e.spF + 0xbe8#64) (e.spF + 0x920#64) curPtr (ts.tagByte :: afterTag) := by
    unfold CliProstBufCursorOwn; simp only [BitVec.add_assoc, BitVec.reduceAdd]
    exact pure_sepConj_intro_left ⟨hbpp, hsl, hcur_bd⟩ Entails.rfl
  sep_rw [hpack_c]
  exact Reaches.mono_pre (by sep_frame)
    (mdp_step_tag_from_20f4 e ts curPtr afterTag pa sa r54 Frame post
      hlen62 hp72 hs72 (mdpMergeSavedRegs_postCall r54 hs hs) hk)

end BugInjection.Proofs.Computational.Tier1a.WeakStatePrev2a
