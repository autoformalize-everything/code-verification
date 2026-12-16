/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.DefsLayout
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.HandshakeBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.StoresDropSpe
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1
import BugInjection.Proofs.Computational.Tier1a.MdpCommon

/-!
# `Historical/WeakState` Stage B Part 2a (`WeakStateDecryptPrekey4a`)

Steps `WeakState`'s `message_decrypt_prekey<Coins>` from `+0x2d50` through:
1. `wsMdpWin_2d50` + `wsMdpWin_2e60` + `wsMdpWin_2c90`: `oldSd'` bounce and
   `SessionRecord::promote_old_session(rec, 0, &oldSd')`.
2. `wsMdpWin_325c`: dropping the single tag-24 `SignalProtocolError` in `errs`
   via `ws_drop_glue_spe_val_ok`.
3. `wsMdpWin_32d0`: freeing `errs` buffer, stashing `pt` at `a.futPtr + 0x280`,
   and invoking `save_identity`, branching to `+0x0060`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

@[expose] public section

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4a

open Arm64 (leBytes64 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open VerifiedLibraries.MuslRust
open CryptoGames.LibsignalSession
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol2
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.StoresDropSpe (
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (ofNat64_add_one_ne_zero)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (reaches_merge_uninit)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid reaches_pers_extract
  sepImp_mp_swap simdV10To15Eq_upd
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (
  split_vec24_4_16_4
)
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
open BugInjection.Proofs.Computational.Tier1a.WeakStateTryDecryptErr1 (
  MacFailSpeOwn
)
open BugInjection.Proofs.Computational.Tier1a.MdpCommon

attribute [local simp]
  memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueSpeValSpec_frameX16 dropGlueSpeValSpec_frameX30
  sessionRecordPromoteOldSessionSpec_frameX16 sessionRecordPromoteOldSessionSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

private theorem ws_maxLog_of_ctx {pl : LinkPlacement} {ctx : SepProp}
    (sub : CodeAtom) (off : Nat) (hlog : ctx ⊢ MaxLogOffCtx pl) :
    ctx ⊢ ptsToU64 ((shiftAtomPl pl messageDecryptPrekeyClosureAtom.id sub.id off).symAddr
      LibsignalBinary.Proofs.Protocol.Placement.maxLogLevelFilterSym) .discarded 0#64 :=
  hlog

private theorem split_vec24_16_8 (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsTo p .full bs =
      (ptsToU128 p .full (word128OfBytesLE bs 0) ∗
       ptsToU64 (p + 16#64) .full (word64OfBytesLE (bs.drop 16) 0)) := by
  dsimp only [ptsToU128, ptsToU64]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hl]),
    List.drop_zero, List.drop_zero,
    show (bs.drop 16).take 8 = bs.drop 16 by rw [List.take_of_length_le (by simp [hl])]]
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 16) (bs2 := bs.drop 16)
    (by simp [hl])
  rw [List.take_append_drop, show (bs.take 16).length = 16 by simp [hl]] at ha
  exact ha

private theorem split_u128_to_u64_pair (p : BitVec 64) {bs : List (BitVec 8)} (hl : bs.length = 24) :
    ptsToU128 p .full (word128OfBytesLE bs 0) =
      (ptsToU64 p .full (word64OfBytesLE bs 0) ∗
       ptsToU64 (p + 8#64) .full (word64OfBytesLE (bs.drop 8) 0)) := by
  dsimp only [ptsToU128, ptsToU64]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes64_word64OfBytesLE (by omega),
    AtomSep.Pure.leBytes64_word64OfBytesLE (by simp [hl]),
    List.drop_zero]
  have h1 : bs.take 16 = bs.take 8 ++ (bs.drop 8).take 8 := by
    conv_lhs => rw [show (16 : Nat) = 8 + 8 from rfl, List.take_add]
  rw [h1]
  have ha := ptsTo_append (addr := p) (dq := .full) (bs1 := bs.take 8)
    (bs2 := (bs.drop 8).take 8) (by simp [hl])
  rw [show (bs.take 8).length = 8 by simp [hl]] at ha
  exact ha

private theorem vec24_cap_add_one_ne_zero {block : BitVec 64 → Nat → SepProp}
    {src dst : BitVec 64} {pt : List (BitVec 8)} (hdst : dst.toNat + 24 ≤ 2 ^ 64) :
    RustVecU8Own block src .full pt ⊢
      ∃ₛ bs : List (BitVec 8),
        ⌜bs.length = 24 ∧ (word64OfBytesLE bs 0 + 1#64 == 0#64) = false⌝ ∗
        ptsTo src .full bs ∗
        (ptsTo dst .full bs -∗ RustVecU8Own block dst .full pt) := by
  unfold RustVecU8Own
  refine AtomSep.sepExists_elim fun cap => AtomSep.sepExists_elim fun buf =>
    pure_sepConj_elim_left fun ⟨hsrc, hle, h63, hne, hbuf⟩ => ?_
  let bs := leBytes64 (BitVec.ofNat 64 cap) ++ leBytes64 buf ++
    leBytes64 (BitVec.ofNat 64 pt.length)
  have hbs : bs.length = 24 := by simp [bs, AtomSep.Pure.leBytes64_length]
  have hw0 : word64OfBytesLE bs 0 = BitVec.ofNat 64 cap := by
    have h1 : leBytes64 (word64OfBytesLE bs 0) = leBytes64 (BitVec.ofNat 64 cap) := by
      rw [AtomSep.Pure.leBytes64_word64OfBytesLE (by omega), List.drop_zero]
      dsimp only [bs]
      rw [List.append_assoc, List.take_append_of_le_length (by simp [AtomSep.Pure.leBytes64_length]),
        List.take_of_length_le (by simp [AtomSep.Pure.leBytes64_length])]
    simpa only [AtomSep.Pure.word64OfBytesLE_leBytes64] using
      congrArg (fun l => word64OfBytesLE l 0) h1
  have hjoin : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 cap) ∗
       ptsToU64 (p + 8#64) .full buf ∗
       ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 pt.length)) =
      ptsTo p .full bs := fun p => by
    dsimp only [bs, ptsToU64]
    have h1 := ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 (BitVec.ofNat 64 cap))
      (bs2 := leBytes64 buf ++ leBytes64 (BitVec.ofNat 64 pt.length))
      (by simp [AtomSep.Pure.leBytes64_length])
    have h2 := ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := leBytes64 buf)
      (bs2 := leBytes64 (BitVec.ofNat 64 pt.length))
      (by simp [AtomSep.Pure.leBytes64_length])
    simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd,
      List.append_assoc] at h1 h2 ⊢
    rw [h1, h2]
  refine Entails.trans ?_ (sepExists_intro _ bs)
  refine pure_sepConj_intro_left ⟨hbs, hw0 ▸ ofNat64_add_one_ne_zero h63⟩ ?_
  rw [← hjoin src]
  refine Entails.trans (by sep_perm :
      (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full buf ∗
       ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 pt.length) ∗
       if cap = 0 then emp else
         ptsTo buf .full pt ∗
           if Dfrac.full = Dfrac.full then
             ptsToUninit (buf + BitVec.ofNat 64 pt.length) (cap - pt.length) ∗ block buf cap
           else emp) ⊢
      (ptsToU64 src .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (src + 8#64) .full buf ∗
       ptsToU64 (src + 16#64) .full (BitVec.ofNat 64 pt.length)) ∗
      (if cap = 0 then emp else
         ptsTo buf .full pt ∗
           if Dfrac.full = Dfrac.full then
             ptsToUninit (buf + BitVec.ofNat 64 pt.length) (cap - pt.length) ∗ block buf cap
           else emp)) ?_
  refine AtomSep.sepConj_mono_right _ (AtomSep.sepImp_intro ?_)
  refine Entails.trans ?_ (sepExists_intro _ cap)
  refine Entails.trans ?_ (sepExists_intro _ buf)
  rw [pure_eq_emp ⟨hdst, hle, h63, hne, hbuf⟩, emp_sepConj, ← hjoin dst]
  sep_perm

/-! ## 1. `ws_stageb_promote_2d50` (`+0x2d50 -> +0x0060`) -/

theorem ws_stageb_promote_2d50 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rD : MachineRegs} {rem paD saD errCap : Nat} {errBuf : BitVec 64}
    {prev0 : List (BitVec 8)} {bobSd oldSd' : ProtoSessionData}
    {pt : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hlog : ctx ⊢ MaxLogOffCtx pl)
    (hp : CliExtProtocol onExit pl ctx m F K pops abortPre)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0)
    (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 208 + pops.callStack + m.mallocStackNeed + m.freeStackNeed ≤ rem)
    (hecap_pos : 1 ≤ errCap) (hecap48 : 48 * errCap < 2 ^ 63)
    (hebuf_nz : errBuf ≠ 0#64) (_hebuf_al : errBuf.toNat % 8 = 0)
    (_hebuf_bd : errBuf.toNat + 48 * errCap ≤ 2 ^ 64)
    (harch_curr : pops.archiveCurrBounded (some bobSd))
    (hpaD : pops.callPhys + mallocPhysCost 32 ≤ paD)
    (hsaD : pops.callSlots + mallocSlotsCost 32 ≤ saD)
    (hspD : rD.sp = rb0.sp - 0xce0#64) (hx19 : rD.x19 = a.futPtr)
    (hx21 : rD.x21 = (rb0.sp - 0xce0#64) + 0xa90#64)
    (hx27 : rD.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hx29 : rD.x29 = rb0.sp - 0x60#64) (hsimdD : SimdV10To15Eq rb0 rD)
    (hk : ∀ (saveFut : BitVec 64) paE saE (rE : MachineRegs),
      paD - pops.callPhys - mallocPhysCost 32 ≤ paE →
      saD - pops.callSlots - mallocSlotsCost 32 ≤ saE →
      rE.sp = rb0.sp - 0xce0#64 → rE.x0 = saveFut →
      rE.x1 = pl.atomAddr saveIdentityFutVtAtom.id →
      rE.x19 = a.futPtr → rE.x26 = (rb0.sp - 0xce0#64) + 0x370#64 →
      rE.x27 = (rb0.sp - 0xce0#64) + 0x210#64 →
      rE.x28 = a.cxPtr → rE.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rE →
      let spF := rb0.sp - 0xce0#64
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0060#64)
        (ctx ∗ regsOwn rE ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
         ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
         SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full
           (pops.promoteOld [prev0] (some bobSd) 0) (some oldSd') ∗
         ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
         RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
         ptsToUninit (a.futPtr + 0x2ac#64) 0x1c ∗
         ptsToU64 (a.futPtr + 0x2c8#64) .full saveFut ∗
         ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
         ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
         BoxedFuture32Ptr3Own m.Block saveFut a.identityStorePtr a.remoteAddrPtr
           (a.ctPtr + 0xc8#64) 0#8 ∗
         ptsToUninit spF 0xd0 ∗
         ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
         ptsToUninit (spF + 0xd8#64) 0xb98 ∗
         MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paE saE ∗ Keep) post) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x2d50#64)
      (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full [prev0] (some bobSd) ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x48 ∗
       ptsToUninit (a.futPtr + 0x2ac#64) 0x52c ∗
       ptsToUninit spF 0x60 ∗
       ptsToU64 (spF + 0x60#64) .full (a.ctPtr + 0xc8#64) ∗
       ptsToU64 (spF + 0x68#64) .full (a.futPtr + 0xe0#64) ∗
       ptsToU64 (spF + 0x70#64) .full a.remoteAddrPtr ∗
       ptsToUninit (spF + 0x78#64) 0x38 ∗
       ptsToU64 (spF + 0xb0#64) .full a.cxPtr ∗
       ptsToUninit (spF + 0xb8#64) 0x18 ∗
       ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0x198 ∗
       PollReadyVecResultOwn m.Block (spF + 0x270#64) (some pt) ∗
       ptsToUninit (spF + 0x2a0#64) 0x128 ∗
       ptsToU64 (spF + 0x3c8#64) .full (BitVec.ofNat 64 errCap) ∗
       ptsToU64 (spF + 0x3d0#64) .full errBuf ∗
       ptsToU64 (spF + 0x3d8#64) .full 1#64 ∗
       ptsToU64 (spF + 0x3e0#64) .full (-1#64) ∗
       ptsToUninit (spF + 0x3e8#64) 0x538 ∗
       ptsToU64 (spF + 0x920#64) .full 0#64 ∗
       ptsToUninit (spF + 0x928#64) 8 ∗
       SessionStructureOwn m.Block (spF + 0x930#64) .full oldSd' ∗
       ptsToUninit (spF + 0xa88#64) 8 ∗
       ptsToUninit (spF + 0xa90#64) 0x1e0 ∗
       MacFailSpeOwn m.Block errBuf ∗
       ptsToUninit (errBuf + 48#64) (48 * (errCap - 1)) ∗
       m.Block errBuf (48 * errCap) ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep) post := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  -- Unpack PollReadyVecResultOwn (some pt) and prepare pt relocation to a.futPtr + 0x280
  dsimp only [PollReadyVecResultOwn]
  sym_open_inv as ⟨tail16Pt, _, hl16Pt⟩
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_apply_sub
    (vec24_cap_add_one_ne_zero (block := m.Block) (src := spF + 0x278#64)
      (dst := a.futPtr + 0x280#64) (pt := pt) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨vecBs24, hvec24, hptCap_ne⟩
  sep_rw [Entails.of_eq (split_vec24_16_8 (spF + 0x278#64) hvec24)]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  -- Split stack scratch areas for 0x2d50..0x333c
  sym_uninit_split spF + 0xa90#64, [344, 8, 16, 8, 0x68]
  sym_uninit_split spF + 0x3e8#64, [8, 8, 8, 344, 0x3c8]
  sym_uninit_split spF + 0xd8#64, [0x178, 16, 4, 12]
  sym_uninit_split a.futPtr + 0x250#64, [0x30, 4, 16, 4]
  sym_uninit_split a.futPtr + 0x2ac#64, [0x1c, 8, 8, 0x500]
  -- 1. wsMdpWin_2d50 (0x2d50..0x2d74 -> 0x2e60)
  refine reaches_pers_extract (ws_maxLog_of_ctx wsMdpWin_2d50 0x2d50 hlog) (hk := ?_)
  refine reaches_with_wsMdp wsMdpWin_2d50 0x2d50 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ _ => ?_
  sym_regs [(by rw [hx29]; dsimp only [spF]; bv_omega : rD.x29 = spF + 0xc80#64)]
  sym_steps; sym_bind_regs r2e60
  exit_mdp_to ctx 0x2e60#64
  -- 2. wsMdpWin_2e60 (0x2e60..0x2ecc -> 0x2c90)
  refine reaches_apply_sub
    (relocAt_of_relocHead (relocHead_sessionStructure m.Block oldSd') (by decide)
      (spF + 0x930#64) (spF + 0xa90#64) (by bv_omega))
    (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨bsSs, hbsSs⟩
  have hmc_len : bsSs.length = (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat := by
    simp [hbsSs]
  have hmc_rem : 0 ≤ rem := Nat.zero_le _
  refine reaches_with_wsMdp wsMdpWin_2e60 0x2e60 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] _ hven1 => ?_
  have _ := hven1 wsMdpWin_2e60.id 0xc
  have _ := hven1 wsMdpWin_2e60.id 0x60
  sym_steps to 0xc
  have hd1 : (spF + 0xa90#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  have hs1 : (spF + 0x930#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftMdpSymOk wsMdpWin_2e60 0x2e60 (mdp_memcpy_uninit_ok .full bsSs hrtPl hrt))
  mdp_bind_call rb0 (simdV10To15Eq_upd hsimdD) rMc1 hcsMc1 hsimdMc1
  sym_reclaim spF + 0x930#64, 344
  sym_steps to 0x3c
  sym_reclaim spF + 0x3e0#64, 16
  sym_steps to 0x60
  have hd2 : (spF + 0x400#64).toNat + (BitVec.zeroExtend 64 (BitVec.truncate 32 344#64)).toNat ≤ 2 ^ 64 := by
    dsimp only [spF]; bv_omega
  sym_call (liftMdpSymOk wsMdpWin_2e60 0x2e60 (mdp_memcpy_uninit_ok .full bsSs hrtPl hrt))
  mdp_bind_call rb0 hsimdMc1 rMc2 hcsMc2 hsimdMc2
  sym_reclaim spF + 0xa90#64, 344
  -- Split [spF + 0x3e0..0x3f0] into two u64s so `ldr x8, [sp, #0x3e0]` sees word0 = ptCap
  sep_rw [Entails.of_eq (split_u128_to_u64_pair (spF + 0x3e0#64) hvec24)]
  sym_steps to 0x6c; sym_branch hpt_ne
  · sym_bind_regs r2c90
    exit_mdp_to ctx 0x2c90#64
    sep_rw [Entails.of_eq (split_u128_to_u64_pair (spF + 0x3e0#64) hvec24).symm]
    -- Forget old [spF + 0x278..0x290] so 2c90 can store pt back there
    sym_reclaim spF + 0x278#64, 16
    sym_reclaim spF + 0x288#64, 8
    -- 3. wsMdpWin_2c90 (0x2c90..0x2cd0 -> 0x325c)
    refine reaches_with_wsMdp wsMdpWin_2c90 0x2c90 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] _ hven2 => ?_
    have _ := hven2 wsMdpWin_2c90.id 0x20
    have _ := hven2 wsMdpWin_2c90.id 0x30
    sym_steps to 0x20
    sym_call (liftMdpSymOk wsMdpWin_2c90 0x2c90 (mdp_memcpy_uninit_ok .full bsSs hrtPl hrt))
    mdp_bind_call rb0 (simdV10To15Eq_upd hsimdMc2) rMc3 hcsMc3 hsimdMc3
    sym_reclaim spF + 0x400#64, 344
    refine reaches_apply_sub
      (sepImp_mp_swap (ptsTo (spF + 0xa90#64) .full bsSs)
        (SessionStructureOwn m.Block (spF + 0xa90#64) .full oldSd'))
      (by sep_frame; exact Entails.rfl) ?_
    sym_steps to 0x30
    have hrec_nz : a.futPtr + 0xe0#64 ≠ 0#64 := by bv_omega
    have hrec_al : (a.futPtr + 0xe0#64).toNat % 8 = 0 := by have := ha.2.2.2.2.1; bv_omega
    have hpr_rem : pops.callStack ≤ rem := by omega
    have hpr_p : 0 < ([prev0] : List (List (BitVec 8))).length ∧
        pops.callPhys ≤ paD ∧ pops.callSlots ≤ saD := ⟨by simp, by omega, by omega⟩
    sym_call (liftMdpSymOk wsMdpWin_2c90 0x2c90
      (hp.session_record_promote_old_ok (a.futPtr + 0xe0#64) (spF + 0xa90#64)
        [prev0] (some bobSd) 0 oldSd' paD saD))
    mdp_bind_call rb0 hsimdMc3 rPro hcsPro hsimdPro
    sym_open_inv as ⟨pa1, sa1, hpa1, hsa1⟩
    sym_steps; sym_bind_regs r325c
    exit_mdp_to ctx 0x325c#64
    -- 4. wsMdpWin_325c (0x325c..0x3280 -> 0x32d0): drop the single tag-24 SPE at errBuf
    dsimp only [MacFailSpeOwn]; sym_open_inv as ⟨errStrBs, errTail16⟩
    refine reaches_with_wsMdp wsMdpWin_325c 0x325c 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] _ hven3 => ?_
    have _ := hven3 wsMdpWin_325c.id 0x14
    sym_steps to 0x14
    have hfree_rem : m.freeStackNeed ≤ rem := by omega
    sym_call (liftMdpAtomOk wsMdpWin_325c 0x325c (by decide)
      (ws_drop_glue_spe_val_ok m errBuf (.withString 24 errStrBs errTail16) pa1 sa1 hpl hctx hrt hm))
    mdp_bind_call rb0 (simdV10To15Eq_upd hsimdPro) rDspe hcsDspe hsimdDspe
    sym_steps; sym_bind_regs r32d0
    exit_mdp_to ctx 0x32d0#64
    -- Merge [errBuf..errBuf + 48*errCap] into ptsToUninit errBuf (48*errCap)
    refine reaches_merge_uninit errBuf 48 (48 * (errCap - 1)) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    -- Reassemble [spF + 0x278..0x290] into 4 + 16 + 4 for wsMdpWin_32d0
    sep_rw [Entails.of_eq (split_vec24_16_8 (spF + 0x278#64) hvec24).symm]
    sep_rw [Entails.of_eq (split_vec24_4_16_4 (spF + 0x278#64) hvec24)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    -- Prepare identityStore pair + save_identity vtable slot
    dsimp only [MdpArgsBlock]
    have hid_pair := ptsToU64_pair_eq (a.futPtr + 0x98#64) a.identityStorePtr
      (pl.atomAddr identityStoreVtAtom.id)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hid_pair ⊢
    sep_rw [Entails.of_eq hid_pair]
    refine reaches_pers_extract (vt_slot_save_id_of_vt hvt) (hk := ?_)
    -- 5. wsMdpWin_32d0 (0x32d0..0x333c -> 0x0060)
    refine reaches_with_wsMdp wsMdpWin_32d0 0x32d0 0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] _ hven4 => ?_
    have _ := hven4 wsMdpWin_32d0.id 0x18
    sym_steps to 0x4; sym_branch hcap_z
    · exfalso
      have h0 : errCap = 0 := by
        have h1 := congrArg BitVec.toNat (beq_iff_eq.mp hcap_z)
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
      omega
    · sym_steps to 0x18
      have hsz_eq : ((BitVec.ofNat 64 errCap + (BitVec.ofNat 64 errCap <<< 1)) <<< 4) =
          BitVec.ofNat 64 (48 * errCap) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
        omega
      have hsz_p : (BitVec.ofNat 64 (48 * errCap)).toNat = 48 * errCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call (liftMdpSymOk wsMdpWin_32d0 0x32d0
        (ptsTo_drop_future_dealloc m errBuf (48 * errCap) pa1 sa1 hrtPl hrt hm))
      mdp_bind_call rb0 (simdV10To15Eq_upd hsimdDspe) rDe hcsDe hsimdDe
      sym_steps to 0x60; sym_step; sym_bind_regs rCallS
      have hsimdCS : SimdV10To15Eq rb0 rCallS := simdV10To15Eq_upd hsimdDe
      refine reaches_mdp_blr rCallS rem
        (hs.save_identity_ok a.identityStorePtr a.remoteAddrPtr (a.ctPtr + 0xc8#64) pa1 sa1)
        hspF_al (by dsimp [saveIdentitySpec, boxed32Ptr3TraitSpec]; omega)
        (by dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]
            rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
            sep_frame; exact Entails.rfl) fun rS1 hcsS1 => ?_
      dsimp only [saveIdentitySpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_s1⟩
      have hsimdS1 : SimdV10To15Eq rb0 rS1 := simdV10To15Eq_step hsimdCS hcsS1
      sym_regs [(by rw [hcsS1.x29_eq]; dsimp only [rCallS, spF]; bv_omega : rS1.x29 = rb0.sp - 0x60#64)]
      sym_steps; sym_bind_regs rE
      exit_mdp_to ctx 0x0060#64
      sep_rw [Entails.of_eq hid_pair.symm]
      -- Repack RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt
      have hpt_out := (split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24).symm
      dsimp only [ptsToU32, ptsToU128] at hpt_out
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt_out
      sep_rw [Entails.of_eq hpt_out]
      refine reaches_apply_sub
        (sepImp_mp_swap (ptsTo (a.futPtr + 0x280#64) .full vecBs24)
          (RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt))
        (by sep_frame; exact Entails.rfl) ?_
      sym_reclaim spF, 0xd0
      sym_reclaim spF + 0xd8#64, 0xb98
      exact Reaches.mono_pre
        (by dsimp only [MdpArgsBlock, ptsToU64, spF]; sep_perm)
        (hk rS1.x0 (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32) rE
          (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
          (simdV10To15Eq_upd hsimdS1))
  · exfalso; simp [bne, hptCap_ne] at hpt_ne

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4a
