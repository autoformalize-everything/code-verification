/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase
public import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1
public import LibsignalBinary.Proofs.Cli.ExtDepsProtocol
public import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.Spec
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
import LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
import LibsignalBinary.Proofs.Cli.HandshakeBase
import LibsignalBinary.Proofs.Cli.HandshakeClone0
import LibsignalBinary.Proofs.Cli.RatchetClone0
import LibsignalBinary.Proofs.Cli.RatchetDrop1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt1
import LibsignalBinary.Proofs.Cli.RatchetEncrypt2
import LibsignalBinary.Proofs.Cli.RatchetEncrypt3
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey1
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront2a
import LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1

/-!
# `Historical/WeakState` `message_decrypt_prekey` Stage B Commit & Epilogue (`WeakStateDecryptPrekey4b`)

Verifies `WeakState`'s Stage B commit & epilogue (`+0x0060 -> rb0.x30`):
1. Polls `save_identity` (`0x0060 -> 0x02b4`) and drops its future (`0x02b4 -> 0x0300`).
2. Checks `opkWord.truncate 32 = 0#32 ≠ 2#32`, copies the 20B `PreKeyOffsets` from
   `a.futPtr + 0x298..0x2ac` to `a.futPtr + 0x2ac..0x2c0`, checks `kyberWord` bit 0 = 1,
   calls & polls `mark_kyber_pre_key_used` (`0x0300 -> 0x0168 -> 0x0354`), and drops its future.
3. Takes `tbz w8, #0, 0x3c4` (no OPK -> skips `remove_pre_key`).
4. Calls, polls, and drops `store_session` (`0x03c4 -> 0x045c`).
5. Stashes `pt` (`a.futPtr + 0x280..0x298`) onto `spF + 0x370..0x384` + `w22`, calls
   `drop_glue<SessionStructure>` on `oldSd'`, drops every element of the non-empty
   `previous_sessions` slice (`ws_drop_prev_slice_at_4a4`), deallocates the outer `prevBuf`
   (`0x0500`), and exits at `0x33bc` writing `PollReadyVecResultOwn (some pt)` + state `1#8`.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 20000

namespace BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Pure
open CryptoGames.LibsignalSession
open CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalSpqrV1
open LibsignalBinary.Generated.Cli
open LibsignalBinary.Proofs.Runtime.Spec
open LibsignalBinary.Proofs.Protocol.DefsLayout
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
)
open LibsignalBinary.Proofs.Cli.HrmSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsTypes
open LibsignalBinary.Proofs.Cli.ExtDepsStoresLayout
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpecs
open LibsignalBinary.Proofs.Cli.ExtDepsStoresSpqr
open LibsignalBinary.Proofs.Cli.ExtDepsProtocol
open LibsignalBinary.Proofs.Cli.HandshakeBase (
  messageDecryptPrekeyClosureAtom
)
open LibsignalBinary.Proofs.Cli.HandshakeClone0 (
  ofNat64_add_one_ne_zero ofNat64_eq_zero_iff reloc_vecU8
)
open LibsignalBinary.Proofs.Cli.RatchetClone0 (ptsToU64_pair_eq pure_eq_emp)
open LibsignalBinary.Proofs.Cli.RatchetDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  reaches_merge_uninit
)
open LibsignalBinary.Proofs.Cli.RatchetEncrypt1
open LibsignalBinary.Proofs.Cli.RatchetEncrypt2
open LibsignalBinary.Proofs.Cli.RatchetEncrypt3
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey0
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekeyFront1 (
  MdpArgsBlock MdpFrontArgs MdpFrontArgsValid reaches_bupd_sub
  reaches_pers_extract reaches_with_fut_vt sepImp_mp_swap simdV10To15Eq_upd
  split_uninit
)
open LibsignalBinary.Proofs.Cli.HandshakeDecryptPrekey3b1 (
  split_vec24_4_16_4
)
open BugInjection.Proofs.Computational.Tier1a.MdpCommon
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyAtoms
open BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekeyBase

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  noopRetSpec_frameX16 noopRetSpec_frameX30
  boxed32Ptr3TraitSpec_frameX16 boxed32Ptr3TraitSpec_frameX30
  saveIdentityPollSpec_frameX16 saveIdentityPollSpec_frameX30
  markKyberPreKeyUsedSpec_frameX16 markKyberPreKeyUsedSpec_frameX30
  markKyberPreKeyUsedPollSpec_frameX16 markKyberPreKeyUsedPollSpec_frameX30
  storeSessionPollSpec_frameX16 storeSessionPollSpec_frameX30
  dropGlueSessionStructureSpec_frameX16 dropGlueSessionStructureSpec_frameX30
  readSlice_zero_leBytes128_pair
  word128OfBytesLE_leBytes128_pair_0 word128OfBytesLE_leBytes128_pair_16

/-! ## 1. Pure Byte / Word Splitting Helpers -/

private theorem u64_eq_pair32_bytes (w : BitVec 64) :
    leBytes64 w = leBytes32 (w.truncate 32) ++ leBytes32 ((w >>> 32).truncate 32) := by
  have hlo : ∀ s, s + 8 ≤ 32 →
      BitVec.extractLsb' s 8 w = BitVec.extractLsb' s 8 (w.truncate 32) := by
    intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show s + i < 32 by omega]
  have hhi : ∀ s, s + 8 ≤ 32 →
      BitVec.extractLsb' (32 + s) 8 w = BitVec.extractLsb' s 8 ((w >>> 32).truncate 32) := by
    intro s hs; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight,
      hi, show s + i < 32 by omega, show 32 + (s + i) = 32 + s + i by omega]
  simp only [leBytes64, leBytes32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨hlo 0 (by decide), hlo 8 (by decide), hlo 16 (by decide), hlo 24 (by decide),
    hhi 0 (by decide), hhi 8 (by decide), hhi 16 (by decide), hhi 24 (by decide)⟩

private theorem ptsToU64_eq_pair32 (p : BitVec 64) (w : BitVec 64) :
    ptsToU64 p .full w =
      (ptsToU32 p .full (w.truncate 32) ∗
       ptsToU32 (p + 4#64) .full ((w >>> 32).truncate 32)) := by
  dsimp only [ptsToU64, ptsToU32]
  rw [u64_eq_pair32_bytes w, ptsTo_append (addr := p) (by simp)]
  simp only [AtomSep.Pure.leBytes32_length]

private theorem kyberWord_lo32 (id : BitVec 32) :
    (1#64 ||| (id.zeroExtend 64 <<< 32)).truncate 32 = 1#32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
  by_cases h0 : i = 0
  · subst h0; simp
  · simp [h0, hi]

private theorem kyberWord_hi32 (id : BitVec 32) :
    ((1#64 ||| (id.zeroExtend 64 <<< 32)) >>> 32).truncate 32 = id := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  simp [hi, show 32 + i < 64 by omega, show 32 + i - 32 = i by omega, show i < 64 by omega]

private theorem ptsTo_u128_append_eq_u32_4 (p : BitVec 64) (lo hi : BitVec 64) :
    ptsTo p .full (leBytes128 (hi ++ lo)) =
      (ptsToU32 p .full (lo.truncate 32) ∗
       ptsToU32 (p + 4#64) .full ((lo >>> 32).truncate 32) ∗
       ptsToU32 (p + 8#64) .full (hi.truncate 32) ∗
       ptsToU32 (p + 12#64) .full ((hi >>> 32).truncate 32)) := by
  rw [AtomSep.Pure.leBytes128_append, (ptsToU64_pair_eq p lo hi).symm, ptsToU64_eq_pair32 p lo,
    ptsToU64_eq_pair32 (p + 8#64) hi]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-! ## 2. Exit Epilogue at `+0x33bc` (`ws_exit_at_33bc`) -/

private theorem ws_exit_at_33bc {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 r : MachineRegs} {rem : Nat} {pt tail40 : List (BitVec 8)}
    {Keep Out : SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (ha : MdpFrontArgsValid a) (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (ht40 : tail40.length = 40)
    (hsp : r.sp = rb0.sp - 0xce0#64) (hx19 : r.x19 = a.futPtr)
    (hx22 : r.x22.truncate 32 = word32OfBytesLE tail40 0)
    (hx23 : r.x23 = -2#64) (hx27 : r.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hsimd : SimdV10To15Eq rb0 r)
    (hwand : (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
      ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
      ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗ Keep) ⊢ Out) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x33bc#64)
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToUninit (a.futPtr + 0x2c0#64) 1 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       ptsToUninit spF 0xd0 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0x298 ∗
       ptsTo (spF + 0x370#64) .full
         (leBytes128 (word128OfBytesLE (tail40.drop 4) 0) ++
          leBytes128 (word128OfBytesLE (tail40.drop 20) 0)) ∗
       ptsToU32 (spF + 0x390#64) .full (word32OfBytesLE (tail40.drop 36) 0) ∗
       ptsToUninit (spF + 0x394#64) 0x8dc ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗
       ((ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
         PollReadyVecResultOwn m.Block a.pollSretPtr (some pt)) ∗
       Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3296) ∗ Out) := by
  dsimp only; set spF := rb0.sp - 0xce0#64
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hsp_lt : spF.toNat + 0xce0 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  sym_uninit_split a.pollSretPtr, [8, 4, 16, 16, 4]
  dsimp only [MdpSavedRegs]
  rw [show rb0.sp - 0x70#64 = spF + 0xc70#64 by dsimp only [spF]; bv_omega]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_with_wsMdp wsMdpWin_33bc 0x33bc 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode _ => ?_
  have _ := hcode
  sym_regs
  sym_steps 19; sym_bind_regs rbFin
  have h10 := hsimd.1; have h11 := hsimd.2.1; have h12 := hsimd.2.2.1
  have h13 := hsimd.2.2.2.1; have h14 := hsimd.2.2.2.2.1; have h15 := hsimd.2.2.2.2.2
  have hcs : CalleeSavedPreserved rb0 rbFin :=
    { x19_eq := by dsimp [rbFin],
      x20_eq := by dsimp [rbFin],
      x21_eq := by dsimp [rbFin],
      x22_eq := by dsimp [rbFin],
      x23_eq := by dsimp [rbFin],
      x24_eq := by dsimp [rbFin],
      x25_eq := by dsimp [rbFin],
      x26_eq := by dsimp [rbFin],
      x27_eq := by dsimp [rbFin],
      x28_eq := by dsimp [rbFin],
      x29_eq := by dsimp [rbFin],
      sp_eq := by dsimp [rbFin, spF]; bv_omega,
      d8_eq := by dsimp [rbFin]; bv_omega,
      d9_eq := by dsimp [rbFin]; bv_omega,
      d10_eq := h10, d11_eq := h11, d12_eq := h12, d13_eq := h13,
      d14_eq := h14, d15_eq := h15 }
  -- Reassemble PollReadyVecResultOwn at a.pollSretPtr
  rw [hx22]
  have h40_eq := (split_tail40_4_16_16_4 (a.pollSretPtr + 8#64) ht40).symm
  dsimp only [ptsToU32, ptsToU128] at h40_eq
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h40_eq
  sep_rw [Entails.of_eq h40_eq]
  have hmp_poll :
      (ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40 ∗
       ((ptsToU64 a.pollSretPtr .full (-2#64) ∗ ptsTo (a.pollSretPtr + 8#64) .full tail40) -∗
         PollReadyVecResultOwn m.Block a.pollSretPtr (some pt))) ⊢
      PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) := by
    rw [← sepConj_assoc]; exact sepImp_mp_swap _ _
  refine reaches_apply_sub hmp_poll (by dsimp only [ptsToU64]; sep_frame; exact Entails.rfl) ?_
  sym_reclaim spF, 3296
  have hfree : (StackBelow spF rem ∗ ptsToUninit spF 3296) ⊢ StackBelow rb0.sp (rem + 3296) := by
    have hsp_eq : spF = rb0.sp - BitVec.ofNat 64 3296 := rfl
    rw [hsp_eq]
    exact Entails.of_eq (stackBelow_free_uninit (sp := rb0.sp) (rem := rem) (frame := 3296) hf_le)
  refine reaches_apply_sub hfree (by sep_frame; exact Entails.rfl) ?_
  have hst1 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) = 1#8 := rfl
  rw [hst1]
  refine reaches_apply_sub hwand (by dsimp only [ptsToU8]; sep_frame; exact Entails.rfl) ?_
  refine Reaches.mono_pre ?_ (Reaches.refl onExit rb0.x30 _)
  refine Entails.trans ?_ (sepExists_intro _ rbFin)
  exact pure_sepConj_intro_left hcs (by sep_cancel)

/-! ## 3. Shared Boxed-Future Drop Helper (`ws_fut_drop_ok`) -/

private def wsFutWinBase : MdpCommitFutSite → Nat
  | .saveId => 0x2b4
  | .markKpk => 0x354
  | .storeSess => 0x3c4

private def wsFutLocalOff : MdpCommitFutSite → Nat
  | .saveId => 0x0
  | .markKpk => 0x0
  | .storeSess => 0x4c

private def wsFutDstOff : MdpCommitFutSite → BitVec 64
  | .saveId => 0x2b0#64
  | .markKpk => 0x2e0#64
  | .storeSess => 0x340#64

private theorem ws_fut_drop_ok (site : MdpCommitFutSite)
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    {rb0 r : MachineRegs} {spF futPtr : BitVec 64}
    {rem pa sa : Nat} {tail40 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64)
    (hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64) (hspF_al : spF.toNat % 16 = 0)
    (hrem : 32 + m.freeStackNeed ≤ rem) (ht40 : tail40.length = 40)
    (hsp : r.sp = spF) (hx19 : r.x19 = a.futPtr) (hx23 : r.x23 = -2#64)
    (hx26 : r.x26 = spF + 0x370#64) (hx27 : r.x27 = spF + 0x210#64)
    (hx28 : r.x28 = a.cxPtr) (hx29 : r.x29 = rb0.sp - 0x60#64)
    (hsimd : SimdV10To15Eq rb0 r)
    (hk : ∀ rOut : MachineRegs,
      rOut.sp = spF → rOut.x19 = a.futPtr → rOut.x23 = -2#64 →
      rOut.x26 = spF + 0x370#64 → rOut.x27 = spF + 0x210#64 →
      rOut.x28 = a.cxPtr → rOut.x29 = rb0.sp - 0x60#64 →
      SimdV10To15Eq rb0 rOut →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
          BitVec.ofNat 64 (wsFutWinBase site + wsFutLocalOff site + 0x4c))
        (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
         ptsToUninit (a.futPtr + 0x2c8#64) 8 ∗
         ptsToUninit (a.futPtr + 0x2d0#64) 8 ∗
         ptsToUninit (spF + wsFutDstOff site) 36 ∗
         ptsToUninit (spF + 0x3e0#64) 48 ∗ m.Heap pa sa ∗ Keep) post) :
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id +
        BitVec.ofNat 64 (wsFutWinBase site + wsFutLocalOff site))
      (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
       ptsToU64 (a.futPtr + 0x2c8#64) .full futPtr ∗
       ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr site.vtAtom.id) ∗
       BoxedFutRawOwn m.Block futPtr 32 ∗
       ptsToUninit (spF + wsFutDstOff site) 36 ∗
       ptsToU64 (spF + 0x3e0#64) .full (-2#64) ∗
       ptsTo (spF + 0x3e8#64) .full tail40 ∗ m.Heap pa sa ∗ Keep) post := by
  have _ := hfut_lt; have _ := hsp_lt; have _ := hspF_al
  have hfree_rem : m.freeStackNeed ≤ rem := by omega
  dsimp only [BoxedFutRawOwn]; sym_open_inv as ⟨hfp_ne, hfp_al, hfp_bnd⟩
  have hsp40 := split_tail40_4_16_16_4 (spF + 0x3e8#64) ht40
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsp40
  sep_rw [hsp40]
  refine reaches_with_fut_vt (site.vtLoaded hs) (hk := ?_); dsimp only
  sym_uninit_split spF + wsFutDstOff site, [32, 4]
  sym_regs
  cases site with
  | saveId =>
    dsimp only [wsFutWinBase, wsFutLocalOff, wsFutDstOff, MdpCommitFutSite.vtAtom] at *
    mdp_fut_drop_arm reaches_with_wsMdp wsMdpWin_02b4 0x2b4 0 0x40 0x2c
      0x30#64 0x300#64 0x2c8#64 0x2d0#64 0x2b0#64 0x3e0#64
  | markKpk =>
    dsimp only [wsFutWinBase, wsFutLocalOff, wsFutDstOff, MdpCommitFutSite.vtAtom] at *
    mdp_fut_drop_arm reaches_with_wsMdp wsMdpWin_0354 0x354 0 0x40 0x2c
      0x30#64 0x3a0#64 0x2c8#64 0x2d0#64 0x2e0#64 0x3e0#64
  | storeSess =>
    dsimp only [wsFutWinBase, wsFutLocalOff, wsFutDstOff, MdpCommitFutSite.vtAtom] at *
    mdp_fut_drop_arm reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0x4c 0x8c 0x78
      0x7c#64 0x45c#64 0x2c8#64 0x2d0#64 0x340#64 0x3e0#64

/-! ## 4. Non-Empty `previous_sessions` Element Drop Loop (`+0x04a4 -> +0x0500`) -/

private theorem ws_drop_prev_slice_at_4a4 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {rb0 : MachineRegs} {spF prevPtr : BitVec 64} {rem pa sa : Nat}
    {w22 : BitVec 32} {post : BitVec 64 → SepProp}
    (hpl : RuntimePlacement pl) (hven : ∀ id off, pl.veneerAt id off = none)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hspF_al : spF.toNat % 16 = 0) (hrem : m.freeStackNeed ≤ rem) :
    ∀ (vs : List (List (BitVec 8))) (v : List (BitVec 8))
      (basePtr : BitVec 64) (r : MachineRegs) (Keep : SepProp),
      basePtr.toNat + 24 * (v :: vs).length ≤ 2 ^ 64 →
      (v :: vs).length < 2 ^ 63 →
      r.sp = spF → r.x19 = a.futPtr → r.x21 = prevPtr →
      r.x22.truncate 32 = w22 → r.x23 = BitVec.ofNat 64 (v :: vs).length →
      r.x24 = basePtr + 8#64 → r.x27 = spF + 0x210#64 →
      SimdV10To15Eq rb0 r →
      (∀ rOut : MachineRegs,
        rOut.sp = spF → rOut.x19 = a.futPtr → rOut.x21 = prevPtr →
        rOut.x22.truncate 32 = w22 → rOut.x27 = spF + 0x210#64 →
        SimdV10To15Eq rb0 rOut →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0500#64)
          (ctx ∗ regsOwn rOut ∗ StackBelow spF rem ∗
           ptsToUninit basePtr (24 * (v :: vs).length) ∗ m.Heap pa sa ∗ Keep) post) →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x04a4#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
         RustVecU8SliceOwn m.Block basePtr .full (v :: vs) ∗ m.Heap pa sa ∗ Keep) post := by
  have hstep4a4 : ∀ (v : List (BitVec 8)) (basePtr : BitVec 64) (r : MachineRegs)
      (n : Nat) (Keep' : SepProp),
      r.sp = spF → r.x19 = a.futPtr → r.x21 = prevPtr →
      r.x22.truncate 32 = w22 → r.x23 = BitVec.ofNat 64 n →
      r.x24 = basePtr + 8#64 → r.x27 = spF + 0x210#64 → SimdV10To15Eq rb0 r →
      (∀ (elCap : Nat) (elBuf : BitVec 64) (rJ : MachineRegs),
        rJ.sp = spF → rJ.x19 = a.futPtr → rJ.x21 = prevPtr →
        rJ.x22.truncate 32 = w22 → rJ.x23 = BitVec.ofNat 64 n →
        rJ.x24 = basePtr + 8#64 → rJ.x27 = spF + 0x210#64 → SimdV10To15Eq rb0 rJ →
        Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0498#64)
          (ctx ∗ regsOwn rJ ∗ StackBelow spF rem ∗
           ptsToU64 basePtr .full (BitVec.ofNat 64 elCap) ∗
           ptsToU64 (basePtr + 8#64) .full elBuf ∗
           ptsToU64 (basePtr + 16#64) .full (BitVec.ofNat 64 v.length) ∗
           m.Heap pa sa ∗ Keep') post) →
      Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x04a4#64)
        (ctx ∗ regsOwn r ∗ StackBelow spF rem ∗
         RustVecU8Own m.Block basePtr .full v ∗ m.Heap pa sa ∗ Keep') post := by
    intro v basePtr r n Keep' hsp hx19 hx21 hx22 hx23 hx24 hx27 hsimd hjoin
    dsimp only [RustVecU8Own]
    sym_open_inv as ⟨elCap, elBuf, _, hel_le, hel63, hel_ne, hel_bd⟩
    have hba8 : (basePtr + 8#64) + (-8#64) = basePtr := by bv_omega
    refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0xe0 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcode hven1 => ?_
    have _ := hcode; have _ := hven1 wsMdpWin_03c4.id 0xf0
    sym_regs
    sym_steps 1; sym_branch hcapz
    · have hc0 : elCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcapz
      subst hc0; simp only [↓reduceIte, emp_sepConj]; sym_bind_regs rZ
      exit_mdp_to ctx 0x0498#64
      exact Reaches.mono_pre (by sep_cancel)
        (hjoin 0 elBuf rZ rfl rfl rfl hx22 rfl rfl rfl (simdV10To15Eq_upd hsimd))
    · have hc_ne : elCap ≠ 0 := fun h0 => by subst h0; simp at hcapz
      simp only [hc_ne, ↓reduceIte]
      refine reaches_forget_ptsTo_len elBuf v.length rfl (by sep_frame; exact Entails.rfl) ?_
      refine reaches_merge_uninit elBuf v.length (elCap - v.length) (by omega)
        (by sep_frame; exact Entails.rfl) ?_
      rw [show v.length + (elCap - v.length) = elCap by omega]
      sym_steps 2
      have hcap_nat : (BitVec.ofNat 64 elCap).toNat = elCap := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      sym_call (liftMdpSymOk wsMdpWin_03c4 0x3c4
        (ptsTo_drop_future_dealloc m elBuf elCap pa sa hpl hrt hm))
      mdp_bind_call rb0 (simdV10To15Eq_upd hsimd) rDe hcsDe hsimdDe
      sym_steps 1; sym_bind_regs rNZ
      exit_mdp_to ctx 0x0498#64
      exact Reaches.mono_pre (by sep_cancel)
        (hjoin elCap elBuf rNZ rfl rfl rfl hx22 rfl rfl rfl (simdV10To15Eq_upd hsimdDe))
  intro vs
  induction vs with
  | nil =>
    intro v basePtr r Keep _ _ hsp hx19 hx21 hx22 hx23 hx24 hx27 hsimd hk
    refine Reaches.mono_pre (by dsimp only [RustVecU8SliceOwn]; sep_cancel)
      (hstep4a4 v basePtr r 1 Keep hsp hx19 hx21 hx22 hx23 hx24 hx27 hsimd
        fun _ _ rJ j_sp j_19 j_21 j_22 j_23 j_24 j_27 j_simd => ?_)
    refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0xd4 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcodeJ _ => ?_
    have _ := hcodeJ; sym_regs; sym_steps 3; sym_bind_regs rOut
    exit_mdp_to ctx 0x0500#64
    sym_reclaim basePtr, 24
    exact Reaches.mono_pre (by simp only [List.length_singleton, Nat.mul_one]; sep_cancel)
      (hk rOut rfl rfl rfl j_22 rfl (simdV10To15Eq_upd j_simd))
  | cons v' vs' ih =>
    intro v basePtr r Keep hbd hlen63 hsp hx19 hx21 hx22 hx23 hx24 hx27 hsimd hk
    rw [show RustVecU8SliceOwn m.Block basePtr .full (v :: v' :: vs') =
        (RustVecU8Own m.Block basePtr .full v ∗
         RustVecU8SliceOwn m.Block (basePtr + 24#64) .full (v' :: vs')) from rfl]
    refine Reaches.mono_pre (by sep_cancel)
      (hstep4a4 v basePtr r (v :: v' :: vs').length
        (RustVecU8SliceOwn m.Block (basePtr + 24#64) .full (v' :: vs') ∗ Keep)
        hsp hx19 hx21 hx22 hx23 hx24 hx27 hsimd
        fun _ _ rJ j_sp j_19 j_21 j_22 j_23 j_24 j_27 j_simd => ?_)
    have hlen_sub : BitVec.ofNat 64 (v :: v' :: vs').length - 1#64 =
        BitVec.ofNat 64 (v' :: vs').length := by
      simp only [List.length_cons] at hlen63 ⊢
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0xd4 hven hctx (by decide) rfl
      (by sep_frame; exact Entails.rfl) fun [_] hcodeJ _ => ?_
    have _ := hcodeJ; sym_regs; sym_steps 2; sym_branch heqz
    · exfalso; have h1 := congrArg BitVec.toNat (beq_iff_eq.mp heqz)
      simp only [BitVec.toNat_ofNat, List.length_cons] at h1 hlen63; omega
    · sym_bind_regs rNext; exit_mdp_to ctx 0x04a4#64
      sym_reclaim basePtr, 24
      have hbd' : (basePtr + 24#64).toNat + 24 * (v' :: vs').length ≤ 2 ^ 64 := by
        simp only [List.length_cons] at hbd ⊢; bv_omega
      refine Reaches.mono_pre (by sep_cancel)
        (ih v' (basePtr + 24#64) rNext (ptsToUninit basePtr 24 ∗ Keep)
          hbd' (by simp at hlen63 ⊢; omega) rfl rfl rfl j_22
          (by dsimp only [rNext]; exact hlen_sub) (by dsimp only [rNext]; bv_omega) rfl
          (simdV10To15Eq_upd j_simd) fun rOut o_sp o_19 o_21 o_22 o_27 o_simd => ?_)
      refine reaches_merge_uninit basePtr 24 (24 * (v' :: vs').length)
        (by simp only [List.length_cons] at hbd ⊢; omega) (by sep_frame; exact Entails.rfl) ?_
      rw [show 24 + 24 * (v' :: vs').length = 24 * (v :: v' :: vs').length by simp; omega]
      exact Reaches.mono_pre (by sep_cancel) (hk rOut o_sp o_19 o_21 o_22 o_27 o_simd)

/-! ## 5. Main Stage B Commit Theorem (`+0x0060 -> rb0.x30`) -/

theorem ws_stageb_commit_0060 {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (a : MdpFrontArgs)
    {F : ShaCompress} {K : MlKem} {pops : CliProtocolModelOps}
    {sops : CliStoresSpqrOps} {abortPre Keep : SepProp}
    {rb0 rD : MachineRegs} {rem paD saD : Nat} {saveFut opkWord : BitVec 64}
    {dqCt dqR dqFs : Dfrac} {entries : FsPath → Option FsEntry}
    {pm : PreKeySignalMessage} {kp : KyberPayload}
    {innerAddrs : Option (List (BitVec 8))}
    {rName : List (BitVec 8)} {rDev : BitVec 8}
    {chIdPeers chKpkOt chKpkLr chSess : DirChanges}
    {chOt' chLr' : DirChanges} {serBs : List (BitVec 8)}
    {prevAfter : List (List (BitVec 8))} {oldSd' : ProtoSessionData}
    {pt : List (BitVec 8)} {Out : SepProp}
    (hpl : WeakStatePlacement pl)
    (hctx : ctx ⊢ WeakStateDecryptPrekeyCtx pl)
    (hvt : ctx ⊢ StoresTraitVtablesLoaded pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hs : CliExtStoresSpqr onExit pl ctx m F K pops sops abortPre)
    (ha : MdpFrontArgsValid a) (hid_80 : a.identityStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hkpk_80 : a.kyberPreKeyStorePtr.toNat + 80 ≤ 2 ^ 64)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hf_le : 3296 ≤ rb0.sp.toNat)
    (hrem : 208 + m.mallocStackNeed + m.freeStackNeed + sops.pollStack ≤ rem)
    (hopk32 : opkWord.truncate 32 = 0#32)
    (hprev_pos : 1 ≤ prevAfter.length)
    (hrn_len : rName.length ≤ 8180)
    (hch_peers : chIdPeers.length ≤ 64) (hch_ot : chKpkOt.length ≤ 64)
    (hch_lr : chKpkLr.length ≤ 64) (hch_sess : chSess.length ≤ 64)
    (hv_peers : DirValidRead entries identitiesDirBytes chIdPeers rName)
    (hpeer_some : ∃ peerOpt, evalPeerIdentity entries chIdPeers rName = some peerOpt)
    (hv_ot : DirValidRead entries oneTimeKyberDirBytes chKpkOt
      (decimalBytes kp.preKeyId.toNat))
    (hv_lr : DirValidRead entries lastResortKyberDirBytes chKpkLr
      (decimalBytes kp.preKeyId.toNat ++ baseKeysSuffixBytes))
    (hmk_ok : evalMarkKyberUsed entries chKpkOt chKpkLr kp.preKeyId pm.signedPreKeyId
      pm.baseKey = (true, chOt', chLr'))
    (hser_bnd : sops.sessSerBounded prevAfter (some oldSd'))
    (hser_ok : sops.sessEnc prevAfter (some oldSd') = some serBs)
    (hpaD : 2 * mallocPhysCost 32 + sops.pollPhys + sops.keyPollPhys +
      sops.sessPollPhys ≤ paD)
    (hsaD : 2 * mallocSlotsCost 32 + sops.pollSlots + sops.keyPollSlots +
      sops.sessPollSlots ≤ saD)
    (hspD : rD.sp = rb0.sp - 0xce0#64) (hx0 : rD.x0 = saveFut)
    (hx1 : rD.x1 = pl.atomAddr saveIdentityFutVtAtom.id)
    (hx19 : rD.x19 = a.futPtr)
    (hx26 : rD.x26 = (rb0.sp - 0xce0#64) + 0x370#64)
    (hx27 : rD.x27 = (rb0.sp - 0xce0#64) + 0x210#64)
    (hx28 : rD.x28 = a.cxPtr)
    (hx29 : rD.x29 = rb0.sp - 0x60#64) (hsimdD : SimdV10To15Eq rb0 rD)
    (hwand : ∀ paE saE,
      paD - 2 * mallocPhysCost 32 - sops.pollPhys - sops.keyPollPhys -
        sops.sessPollPhys ≤ paE →
      saD - 2 * mallocSlotsCost 32 - sops.pollSlots - sops.keyPollSlots -
        sops.sessPollSlots ≤ saE →
      (PollReadyVecResultOwn m.Block a.pollSretPtr (some pt) ∗
       ptsToUninit a.futPtr 0x2c0 ∗ ptsToU8 (a.futPtr + 0x2c0#64) .full 1#8 ∗
       ptsToUninit (a.futPtr + 0x2c1#64) 0x517 ∗
       MdpCommitDirs m a dqCt dqR dqFs entries pm innerAddrs rName rDev
         (dirUpsert chIdPeers rName pm.identityKey.publicKey.serialize) chOt' chLr'
         (dirUpsert chSess (addressTextBytes rName rDev) serBs) ∗
       m.Heap paE saE ∗ Keep) ⊢ Out) :
    let spF := rb0.sp - 0xce0#64
    Reaches onExit (pl.atomAddr messageDecryptPrekeyClosureAtom.id + 0x0060#64)
      (ctx ∗ regsOwn rD ∗ StackBelow spF rem ∗ ptsToUninit a.pollSretPtr 48 ∗
       ptsToUninit a.futPtr 0x70 ∗ MdpArgsBlock pl (a.futPtr + 0x70#64) a ∗
       SessionRecordRawOwn m.Block (a.futPtr + 0xe0#64) .full prevAfter (some oldSd') ∗
       ptsToUninit (a.futPtr + 0x250#64) 0x30 ∗
       RustVecU8Own m.Block (a.futPtr + 0x280#64) .full pt ∗
       ptsToU64 (a.futPtr + 0x298#64) .full opkWord ∗
       ptsToU64 (a.futPtr + 0x2a0#64) .full (1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)) ∗
       ptsToU32 (a.futPtr + 0x2a8#64) .full pm.signedPreKeyId ∗
       ptsToUninit (a.futPtr + 0x2ac#64) 0x1c ∗
       ptsToU64 (a.futPtr + 0x2c8#64) .full saveFut ∗
       ptsToU64 (a.futPtr + 0x2d0#64) .full (pl.atomAddr saveIdentityFutVtAtom.id) ∗
       ptsToUninit (a.futPtr + 0x2d8#64) 0x500 ∗
       BoxedFuture32Ptr3Own m.Block saveFut a.identityStorePtr a.remoteAddrPtr
         (a.ctPtr + 0xc8#64) 0#8 ∗
       MdpCommitDirs m a dqCt dqR dqFs entries pm innerAddrs rName rDev
         chIdPeers chKpkOt chKpkLr chSess ∗
       ptsToUninit spF 0xd0 ∗ ptsToU64 (spF + 0xd0#64) .full a.pollSretPtr ∗
       ptsToUninit (spF + 0xd8#64) 0xb98 ∗
       MdpSavedRegs (rb0.sp - 0x70#64) rb0 ∗ m.Heap paD saD ∗ Keep)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
        StackBelow rb0.sp (rem + 3296) ∗ Out) := by
  dsimp only [MdpCommitDirs]; set spF := rb0.sp - 0xce0#64
  have hrtPl : RuntimePlacement pl := hpl.runtime
  have hven : ∀ id off, pl.veneerAt id off = none := hpl.no_veneers
  have hsret_48 : a.pollSretPtr.toNat + 48 ≤ 2 ^ 64 := ha.2.2.1
  have hfut_al : a.futPtr.toNat % 16 = 0 := ha.2.2.2.2.1
  have hfut_lt : a.futPtr.toNat + 0x7d8 ≤ 2 ^ 64 := ha.2.2.2.2.2.1
  have hsp_lt : spF.toNat + 0xc70 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hspF_al : spF.toNat % 16 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_al : (spF + 0x3e0#64).toNat % 8 = 0 := by dsimp only [spF]; bv_omega
  have h3e0_48 : (spF + 0x3e0#64).toNat + 48 ≤ 2 ^ 64 := by dsimp only [spF]; bv_omega
  have hf8_al : (a.futPtr + 0xf8#64).toNat % 8 = 0 := by bv_omega
  have hf8_nz : a.futPtr + 0xf8#64 ≠ 0#64 := by bv_omega
  sym_uninit_split spF + 0xd8#64,
    [0x1d8, 36, 12, 36, 0x3c, 36, 12, 16, 4, 12, 4, 0x4c, 48, 0x860]
  sym_uninit_split a.futPtr + 0x2ac#64, [16, 4, 1, 7]
  -- 1. Poll save_identity at 0x0060 -> 0x02b4
  dsimp only [CliAddressOwn]; sym_open_inv as ⟨pad7R, hrem32, hl7R⟩
  dsimp only [PreKeySignalMessageOwn]; sym_open_inv as ⟨pad7Pm, hct248, hpad7Pm⟩
  have href_in := mdp_cliAddr_ref_in (block := m.Block) (p := a.remoteAddrPtr)
    (dq := dqR) (name := rName) (dev := rDev) hrem32
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_with_fut_vt hs.vt_save_identity (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0060 0x60 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode0 _ => ?_
  have _ := hcode0
  sym_regs
  sym_steps 3; sym_step; sym_bind_regs rPollS
  have hsimdPS : SimdV10To15Eq rb0 rPollS := simdV10To15Eq_upd hsimdD
  refine reaches_mdp_blr rPollS rem
    (hs.poll_save_identity_ok (spF + 0x3e0#64) saveFut a.identityStorePtr
        a.remoteAddrPtr (a.ctPtr + 0xc8#64) dqR dqCt dqFs entries chIdPeers
        rName rDev pm.identityKey paD saD)
    hspF_al (by dsimp [saveIdentityPollSpec]; omega)
    (by dsimp only [saveIdentityPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hid_80, hrn_len, hch_peers,
          hv_peers, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rS2 hcsS2 => ?_
  dsimp only [saveIdentityPollSpec, CliAddressRef]
  sym_open_inv as ⟨pa1, sa1, hpa1, hsa1, _⟩
  rcases hpeer_some with ⟨peerOpt, hpeer_eq⟩
  rw [hpeer_eq]; dsimp only [PollReadyBoolResultOwn]
  sym_open_inv as ⟨tail39, _, hl39⟩
  let replaced := match peerOpt with | some known => known != pm.identityKey | none => false
  let bs40S : List (BitVec 8) := (if replaced then 1#8 else 0#8) :: tail39
  have hbs40S : bs40S.length = 40 := by simp [bs40S, hl39]
  have hjoin40S := mdp_join_u8_tail39 (spF + 0x3e0#64) (if replaced then 1#8 else 0#8) hl39
  dsimp only [replaced] at hjoin40S; sep_rw [hjoin40S]
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block saveFut a.identityStorePtr a.remoteAddrPtr
      (a.ctPtr + 0xc8#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdS2 : SimdV10To15Eq rb0 rS2 := simdV10To15Eq_step hsimdPS hcsS2
  sym_regs
  dsimp only [resultOkNeg2Word]; sym_steps 3; sym_bind_regs r02b4
  exit_mdp_to ctx 0x02b4#64
  -- 2. Drop save_identity future (0x02b4 -> 0x0300)
  refine Reaches.mono_pre
    (by dsimp only [wsFutDstOff, MdpCommitFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (ws_fut_drop_ok .saveId m a hs (r := r02b4) (rem := rem) hrtPl hven hctx hrt hm
      hfut_lt hsp_lt hspF_al (by omega) hbs40S rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdS2)
      (fun r0300 f_sp f_19 _ f_26 f_27 f_28 f_29 f_simd => ?_))
  dsimp only [wsFutWinBase, wsFutLocalOff, wsFutDstOff] at *
  -- 3. Check opkWord.truncate 32 = 0 ≠ 2, copy 20B PreKeyOffsets, call mark_kyber_pre_key_used -> 0x0168
  let kyberWord : BitVec 64 := 1#64 ||| (kp.preKeyId.zeroExtend 64 <<< 32)
  have hopk_sp := ptsToU64_eq_pair32 (a.futPtr + 0x298#64) opkWord
  rw [hopk32] at hopk_sp
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopk_sp
  sep_rw [Entails.of_eq hopk_sp]
  dsimp only [MdpArgsBlock]
  have hkpk_pair := ptsToU64_pair_eq (a.futPtr + 0xc8#64) a.kyberPreKeyStorePtr
    (pl.atomAddr kyberPreKeyStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hkpk_pair ⊢
  sep_rw [Entails.of_eq hkpk_pair]
  refine reaches_pers_extract (vt_slot_mark_kpk_of_vt hvt) (hk := ?_)
  refine reaches_with_wsMdp wsMdpWin_02b4 0x2b4 0x4c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode1 _ => ?_
  have _ := hcode1
  sym_regs
  sym_steps 3
  -- Rejoin [a.futPtr + 0x298..0x2a8] into 16B for `314: ldr q0, [x8]`
  sep_rw [Entails.of_eq hopk_sp.symm]
  have h298_join := ptsToU64_pair_eq (a.futPtr + 0x298#64) opkWord kyberWord
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h298_join
  sep_rw [Entails.of_eq h298_join]
  sym_steps 5
  -- Split [a.futPtr + 0x2ac..0x2bc] into 4 u32s: 0#32, opkHi, 1#32, kp.preKeyId
  have h2ac_4 := ptsTo_u128_append_eq_u32_4 (a.futPtr + 0x2ac#64) opkWord kyberWord
  rw [hopk32, kyberWord_lo32, kyberWord_hi32] at h2ac_4
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h2ac_4
  sep_rw [Entails.of_eq h2ac_4]
  sym_steps 9; sym_step; sym_bind_regs rCallK
  have hsimdCK : SimdV10To15Eq rb0 rCallK := simdV10To15Eq_upd f_simd
  refine reaches_mdp_blr rCallK rem
    (hs.mark_kpk_ok a.kyberPreKeyStorePtr (a.ctPtr + 0xa8#64)
        kp.preKeyId pm.signedPreKeyId pa1 sa1)
    hspF_al (by dsimp [markKyberPreKeyUsedSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedSpec]
        rw [pure_eq_emp ⟨rfl, by dsimp only [rCallK]; simp,
          by dsimp only [rCallK]; simp, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK1 hcsK1 => ?_
  dsimp only [markKyberPreKeyUsedSpec]; sym_open_inv as ⟨hvt_k1⟩
  have hsimdK1 : SimdV10To15Eq rb0 rK1 := simdV10To15Eq_step hsimdCK hcsK1
  sym_regs
  sym_steps 3; sym_bind_regs r0168
  exit_mdp_to ctx 0x0168#64
  sep_rw [Entails.of_eq hkpk_pair.symm]
  -- 4. Poll mark_kyber_pre_key_used at 0x0168 -> 0x0354
  refine reaches_with_fut_vt hs.vt_mark_kpk (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_0168 0x168 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode2 _ => ?_
  have _ := hcode2
  sym_steps 3; sym_step; sym_bind_regs rPollK
  have hsimdPK : SimdV10To15Eq rb0 rPollK := simdV10To15Eq_upd (simdV10To15Eq_upd hsimdK1)
  refine reaches_mdp_blr rPollK rem
    (hs.poll_mark_kpk_ok (spF + 0x3e0#64) rK1.x0 a.kyberPreKeyStorePtr
        (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId dqCt dqFs entries
        chKpkOt chKpkLr pm.baseKey (pa1 - mallocPhysCost 32) (sa1 - mallocSlotsCost 32))
    hspF_al (by dsimp [markKyberPreKeyUsedPollSpec]; omega)
    (by dsimp only [markKyberPreKeyUsedPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hkpk_80, hch_ot, hch_lr,
          hv_ot, hv_lr, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rK2 hcsK2 => ?_
  dsimp only [markKyberPreKeyUsedPollSpec]; rw [hmk_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa2, sa2, hpa2, hsa2, tail40K, _, ht40K⟩
  rw [show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega]
  refine reaches_apply_sub
    (mdp_repack_pm_top (block := m.Block) (ctPtr := a.ctPtr) (dqCt := dqCt)
      (pm := pm) (innerAddrs := innerAddrs) hct248 hpad7Pm)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32MarkKyber_to_raw m.Block rK1.x0 a.kyberPreKeyStorePtr
      (a.ctPtr + 0xa8#64) kp.preKeyId pm.signedPreKeyId 1#8)
    (by sep_frame; exact Entails.rfl) ?_
  have hsimdK2 : SimdV10To15Eq rb0 rK2 := simdV10To15Eq_step hsimdPK hcsK2
  sym_regs
  sym_steps 3; sym_bind_regs r0354
  exit_mdp_to ctx 0x0354#64
  -- 5. Drop mark_kyber_used future (0x0354 -> 0x03a0), then tbz w8, #0, 0x3c4 (no OPK!)
  refine Reaches.mono_pre
    (by dsimp only [wsFutDstOff, MdpCommitFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (ws_fut_drop_ok .markKpk m a hs (r := r0354) (rem := rem) hrtPl hven hctx hrt hm
      hfut_lt hsp_lt hspF_al (by omega) ht40K rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdK2)
      (fun r03a0 k_sp k_19 _ k_26 k_27 k_28 k_29 k_simd => ?_))
  dsimp only [wsFutWinBase, wsFutLocalOff, wsFutDstOff] at *
  refine reaches_with_wsMdp wsMdpWin_0354 0x354 0x4c hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3a _ => ?_
  have _ := hcode3a
  sym_regs
  sym_steps 2; sym_bind_regs r03c4
  exit_mdp_to ctx 0x03c4#64
  -- 6. Call & poll store_session (0x03c4 -> 0x0410)
  have hsess_pair := ptsToU64_pair_eq (a.futPtr + 0x88#64) a.sessionStorePtr
    (pl.atomAddr sessionStoreVtAtom.id)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsess_pair ⊢
  sep_rw [Entails.of_eq hsess_pair]
  refine reaches_pers_extract (vt_slot_store_session_of_vt hvt) (hk := ?_)
  refine reaches_with_fut_vt hs.vt_store_session (hk := ?_); dsimp only
  refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode3 _ => ?_
  have _ := hcode3
  sym_steps 4; sym_step; sym_bind_regs rCallT
  have hsimdCT : SimdV10To15Eq rb0 rCallT := simdV10To15Eq_upd (simdV10To15Eq_upd k_simd)
  refine reaches_mdp_blr rCallT rem
    (hs.store_session_ok a.sessionStorePtr a.remoteAddrPtr (a.futPtr + 0xe0#64) pa2 sa2)
    hspF_al (by dsimp [storeSessionSpec, boxed32Ptr3TraitSpec]; omega)
    (by dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]
        rw [pure_eq_emp ⟨rfl, rfl, rfl, by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT1 hcsT1 => ?_
  dsimp only [storeSessionSpec, boxed32Ptr3TraitSpec]; sym_open_inv as ⟨hvt_t1⟩
  have hsimdT1 : SimdV10To15Eq rb0 rT1 := simdV10To15Eq_step hsimdCT hcsT1
  sym_regs
  sym_steps 5; sym_step; sym_bind_regs rPollT
  have hsimdPT : SimdV10To15Eq rb0 rPollT := simdV10To15Eq_upd hsimdT1
  refine reaches_apply_sub href_in (by sep_frame; exact Entails.rfl) ?_
  refine reaches_mdp_blr rPollT rem
    (hs.poll_store_session_ok (spF + 0x3e0#64) rT1.x0 a.sessionStorePtr
        a.remoteAddrPtr (a.futPtr + 0xe0#64) dqR .full chSess rName rDev prevAfter (some oldSd')
        (pa2 - mallocPhysCost 32) (sa2 - mallocSlotsCost 32))
    hspF_al (by dsimp [storeSessionPollSpec]; omega)
    (by dsimp only [storeSessionPollSpec]
        rw [pure_eq_emp ⟨rfl, rfl, h3e0_al, h3e0_48, hrn_len, hch_sess, hser_bnd,
          by omega, by omega⟩, emp_sepConj]
        sep_frame; exact Entails.rfl) fun rT2 hcsT2 => ?_
  dsimp only [storeSessionPollSpec, CliAddressRef]; rw [hser_ok]; dsimp only
  dsimp only [PollReadyUnitResultOwn, resultOkNeg2Word]; simp only [↓reduceIte]
  sym_open_inv as ⟨pa3, sa3, hpa3, hsa3, tail40T, _, ht40T⟩
  rw [show (spF + 0x3e0#64) + 8#64 = spF + 0x3e8#64 by bv_omega]
  refine reaches_apply_sub
    (mdp_repack_cliAddr (block := m.Block) (p := a.remoteAddrPtr) (dq := dqR)
      (name := rName) (dev := rDev) hrem32 hl7R)
    (by sep_frame; exact Entails.rfl) ?_
  refine reaches_bupd_sub
    (boxedFut32Ptr3_to_raw m.Block rT1.x0 a.sessionStorePtr a.remoteAddrPtr
      (a.futPtr + 0xe0#64) 1#8) (by sep_frame; exact Entails.rfl) ?_
  have hsimdT2 : SimdV10To15Eq rb0 rT2 := simdV10To15Eq_step hsimdPT hcsT2
  sym_regs
  sym_steps 3; sym_bind_regs r0410
  exit_mdp_to ctx 0x0410#64
  sep_rw [Entails.of_eq hsess_pair.symm]
  -- 7. Drop store_session future (0x0410 -> 0x045c)
  refine Reaches.mono_pre
    (by dsimp only [wsFutDstOff, MdpCommitFutSite.vtAtom]; sep_frame; exact Entails.rfl)
    (ws_fut_drop_ok .storeSess m a hs (r := r0410) (rem := rem) hrtPl hven hctx hrt hm
      hfut_lt hsp_lt hspF_al (by omega) ht40T rfl rfl rfl rfl rfl rfl rfl
      (simdV10To15Eq_upd hsimdT2)
      (fun r045c t_sp t_19 _ t_26 t_27 t_28 t_29 t_simd => ?_))
  dsimp only [wsFutWinBase, wsFutLocalOff, wsFutDstOff] at *
  -- 8. Copy pt to stack, drop SessionStructure, drop prevAfter slice, dealloc prevPtr, exit 0x33bc
  sep_rw [reloc_vecU8 m.Block .full pt (a.futPtr + 0x280#64) (a.pollSretPtr + 8#64) (by bv_omega)]
  sym_open_inv as ⟨vecBs24, hvec24⟩
  sep_rw [split_vec24_4_16_4 (a.futPtr + 0x280#64) hvec24]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (a.futPtr + 0xe0#64) + 0x18#64 = a.futPtr + 0xf8#64 by bv_omega]
  sym_open_inv as ⟨_⟩
  sep_rw [sessionStructure_peek_cap (block := m.Block) (a.futPtr + 0xf8#64) oldSd']
  sym_open_inv as ⟨ssCap, ssRest, hss63⟩
  dsimp only [RustVecVecU8Own]
  sym_open_inv as ⟨prevCap, prevPtr, _, hprev_le, hprevCap63, hprev24_63,
    hprev_ne, hprev_al, hprev_bnd⟩
  have hprevCap_ne : prevCap ≠ 0 := by omega
  simp only [hprevCap_ne, ↓reduceIte]
  have hprev_pair := ptsToU64_pair_eq (a.futPtr + 0xe8#64) prevPtr
    (BitVec.ofNat 64 prevAfter.length)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hprev_pair ⊢
  sep_rw [Entails.of_eq hprev_pair]
  refine reaches_with_wsMdp wsMdpWin_03c4 0x3c4 0x98 hven hctx (by decide) rfl
    (by sep_frame; exact Entails.rfl) fun [_] hcode4 hven4 => ?_
  have _ := hcode4; have _ := hven4 wsMdpWin_03c4.id 0xc0
  sym_regs
  sym_steps 9; sym_branch hcmn_ss
  · exact False.elim (Bool.eq_false_iff.mp (ofNat64_add_one_ne_zero hss63) hcmn_ss)
  · refine reaches_apply_sub
      (sepImp_mp_swap (ptsToU64 (a.futPtr + 0xf8#64) .full (BitVec.ofNat 64 ssCap) ∗ ssRest)
        (SessionStructureOwn m.Block (a.futPtr + 0xf8#64) .full oldSd'))
      (by sep_frame; exact Entails.rfl) ?_
    have hdrop_rem : m.freeStackNeed ≤ rem := by omega
    sym_call (liftMdpAtomOk wsMdpWin_03c4 0x3c4 (by decide)
      (ws_drop_glue_session_structure_ok m (a.futPtr + 0xf8#64) oldSd' pa3 sa3
        hpl hctx hrt hm))
    mdp_bind_call rb0 (simdV10To15Eq_upd t_simd) rDrop hcsDrop hsimdDrop
    have hw22_drop : rDrop.x22.truncate 32 = word32OfBytesLE vecBs24 0 := by
      dsimp only [rDrop]; simp
    sym_steps 1; sym_branch hplen_z
    · exfalso
      have h0 := (ofNat64_eq_zero_iff (by omega)).mp hplen_z; omega
    · sym_steps 2; sym_bind_regs r04a4
      exit_mdp_to ctx 0x04a4#64
      -- Drop every element of prevAfter (`prevAfter = pv :: pvs`)
      cases hpa_eq : prevAfter with
      | nil => simp [hpa_eq] at hprev_pos
      | cons pv pvs =>
        rw [hpa_eq] at hprev_le
        have hlen_lt : (pv :: pvs).length < 2 ^ 63 := by omega
        have hbd_sl : prevPtr.toNat + 24 * (pv :: pvs).length ≤ 2 ^ 64 := by omega
        refine Reaches.mono_pre (by sep_frame; exact Entails.rfl)
          (ws_drop_prev_slice_at_4a4 m a (rb0 := rb0) (spF := spF) (prevPtr := prevPtr)
            (rem := rem) (pa := pa3) (sa := sa3) (w22 := word32OfBytesLE vecBs24 0)
            hrtPl hven hctx hrt hm hspF_al hdrop_rem pvs pv prevPtr r04a4 _
            hbd_sl hlen_lt rfl rfl rfl hw22_drop
            (by dsimp only [r04a4]; rw [hpa_eq]) rfl rfl
            (simdV10To15Eq_upd hsimdDrop)
            (fun r0500 d_sp d_19 d_21 d_22 d_27 d_simd => ?_))
        -- Merge dropped elements + tail capacity into ptsToUninit prevPtr (24 * prevCap)
        refine reaches_merge_uninit prevPtr (24 * (pv :: pvs).length)
          (24 * (prevCap - (pv :: pvs).length)) (by omega)
          (by sep_frame; exact Entails.rfl) ?_
        rw [show 24 * (pv :: pvs).length + 24 * (prevCap - (pv :: pvs).length) = 24 * prevCap by omega]
        -- 9. wsMdpWin_0500: dealloc(prevPtr, 24 * prevCap, 8) -> 0x33bc
        refine reaches_with_wsMdp wsMdpWin_0500 0x500 0 hven hctx (by decide) rfl
          (by sep_frame; exact Entails.rfl) fun [_] hcode5 hven5 => ?_
        have _ := hcode5; have _ := hven5 wsMdpWin_0500.id 0x18
        sym_regs
        sym_steps 1; sym_branch hcapz5
        · exfalso; exact hprevCap_ne ((ofNat64_eq_zero_iff (by omega)).mp hcapz5)
        · sym_steps 4
          have hsz24 : ((BitVec.ofNat 64 prevCap + (BitVec.ofNat 64 prevCap <<< 1)) <<< 3) =
              BitVec.ofNat 64 (24 * prevCap) := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
            omega
          have hsz24_p : (BitVec.ofNat 64 (24 * prevCap)).toNat = 24 * prevCap := by
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          sym_call (liftMdpSymOk wsMdpWin_0500 0x500
            (ptsTo_drop_future_dealloc m prevPtr (24 * prevCap) pa3 sa3 hrtPl hrt hm))
          mdp_bind_call rb0 (simdV10To15Eq_upd d_simd) rFv hcsFv hsimdFv
          sym_steps 2; sym_bind_regs r33bc
          exit_mdp_to ctx 0x33bc#64
          -- Materialize 12B + 4B tail padding at spF + 0x384..0x394 for PollReadyVecResultOwn
          refine reaches_materialize_uninit (spF + 0x384#64) 12 (by sep_frame; exact Entails.rfl)
            fun t12 ht12 => ?_
          refine reaches_materialize_uninit (spF + 0x390#64) 4 (by sep_frame; exact Entails.rfl)
            fun t4 ht4 => ?_
          let tail16 : List (BitVec 8) := t12 ++ t4
          let tail40 : List (BitVec 8) := vecBs24 ++ tail16
          have ht16 : tail16.length = 16 := by simp [tail16, ht12, ht4]
          have ht40 : tail40.length = 40 := by simp [tail40, hvec24, ht16]
          have hw0_eq := mdp_vec24_tail40_w0 (t12 := t12) (t4 := t4) hvec24
          have h370_32 := mdp_vec24_tail40_pack (spF + 0x370#64) hvec24 ht12 ht4
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h370_32
          sep_rw [Entails.of_eq h370_32]
          refine reaches_apply_sub (mdp_wand_poll_vec hsret_48 hvec24 ht16)
            (by sep_frame; exact Entails.rfl) ?_
          rw [hpa_eq] at hprev_pair
          sep_rw [Entails.of_eq hprev_pair.symm]
          sym_reclaim a.futPtr, 0x2c0
          sym_reclaim a.futPtr + 0x2c1#64, 0x517
          sym_reclaim spF + 0xd8#64, 0x298
          sym_reclaim spF + 0x394#64, 0x8dc
          have hw22_fv : r33bc.x22.truncate 32 = word32OfBytesLE tail40 0 := by
            dsimp only [r33bc]; rw [← hw0_eq]; exact d_22
          have hwand3 := hwand pa3 sa3 (by omega) (by omega)
          dsimp only [MdpCommitDirs] at hwand3
          exact Reaches.mono_pre (by sep_cancel)
            (ws_exit_at_33bc m a hven hctx ha hsp0 hf_le ht40 rfl rfl hw22_fv rfl rfl
              (simdV10To15Eq_upd hsimdFv) hwand3)

end BugInjection.Proofs.Computational.Tier1a.WeakStateDecryptPrekey4b
