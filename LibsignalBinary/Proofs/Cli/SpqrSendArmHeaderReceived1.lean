/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64 -- proof-setup: allow-public-import
public import ProofLib -- proof-setup: allow-public-import
public import VerifiedLibraries.Mallocng -- proof-setup: allow-public-import
public import VerifiedLibraries.RustStd -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Model -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendOwn -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendExtDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendCutPoints -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsLayout

/-!
# `States::HeaderReceived` Budgets & Shared `0x0524..0x05d4` Prefix (`Cli.SpqrSendArmHeaderReceived1`)

Defines `HeaderReceived` arm heap/stack budgets and proves the shared `0x0524..0x05d4` prefix
(`header_received_to_05d4`) leading into `mlkemEncaps1Sym` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs CalleeSavedPreserved Reaches
  ptsTo ptsToU64 ptsToUninit regsOwn StackBelow ptsTo_append ptsToUninit_add
  sepConj_assoc sepConj_mono sepExists_sepConj_left)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (callocNonOomSpec rdlAllocZeroedSpec_frameX16
  rdlAllocZeroedSpec_frameX30)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (spqrPolyApi spqrAuthApi)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx RuntimeSatisfiesModule)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState coinsDraw coinsDraw_fst_length)
open LibsignalBinary.Proofs.Cli.SpqrSendPlacement (spqrSendCoinsAtom
  CliSpqrSendPlacement CliSpqrSendLoadedCtx)
open LibsignalBinary.Proofs.Cli.SpqrSendDefs (SpqrByteVecOwn AuthenticatorOwn PolyDecoderOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendOwn (UnchunkedHeaderReceivedOwn StatesOwn)
open LibsignalBinary.Proofs.Cli.SpqrSendExtDeps (CliSpqrSendBudgets)
open LibsignalBinary.Proofs.Cli.SpqrSendCutPoints (SimdCalleeSaved simdCalleeSaved_of_call)
open LibsignalBinary.Proofs.Cli.SpqrSendKemHelpers (ctx_send_code ctx_coins_fill_drop_ok
  reaches_forget_ptsTo reaches_materialize_pull leBytes128_word128_exact AuthHdrChunks AuthHeapOwn
  authenticatorOwn_to_chunks)

attribute [local simp] rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30
attribute [local irreducible] CliSpqrSendLoadedCtx
set_option maxRecDepth 100000

/-! ## 1. Arm Heap & Stack Budgets -/

/-- Heap physical cost up to `mlkemEncaps1Sym` entry (`0x0524..0x05d4`). -/
@[expose] def headerReceivedStuckPhys : Nat :=
  mallocPhysCost 2080 + mallocPhysCost 32

/-- Heap slot cost up to `mlkemEncaps1Sym` entry (`0x0524..0x05d4`). -/
@[expose] def headerReceivedStuckSlots : Nat :=
  mallocSlotsCost 2080 + mallocSlotsCost 32

/-- Physical-page heap budget consumed by the `States::HeaderReceived` arm (`0x0524..0x0944`). -/
@[expose] def headerReceivedArmPhys (B : CliSpqrSendBudgets) : Nat :=
  mallocPhysCost 2080 + mallocPhysCost 32 + mallocPhysCost 960 + mallocPhysCost 41 +
    B.hkdfToVecPhys + B.authUpdatePhys + mallocPhysCost 960 + B.encodeBytesPhys 960 + B.nextChunkPhys

/-- Heap-slot budget consumed by the `States::HeaderReceived` arm (`0x0524..0x0944`). -/
@[expose] def headerReceivedArmSlots (B : CliSpqrSendBudgets) : Nat :=
  mallocSlotsCost 2080 + mallocSlotsCost 32 + mallocSlotsCost 960 + mallocSlotsCost 41 +
    B.hkdfToVecSlots + B.authUpdateSlots + mallocSlotsCost 960 + B.encodeBytesSlots 960 + B.nextChunkSlots

/-- Callee downward stack headroom required by the `States::HeaderReceived` arm (`0x0524..0x0944`). -/
@[expose] def headerReceivedArmStack {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (B : CliSpqrSendBudgets) (callocStack : Nat) : Nat :=
  Nat.max 80 (Nat.max (Nat.max 48 callocStack) (Nat.max B.mlkemEncaps1Stack
    (Nat.max m.mallocStackNeed (Nat.max B.hkdfToVecStack
      (Nat.max B.authUpdateStack (Nat.max B.encodeBytesStack
        (Nat.max B.nextChunkStack m.freeStackNeed)))))))

/-! ## 2. Shared `0x0524..0x05d4` Prefix -/

private theorem simd_eq {rb0 rb1 rb2 : MachineRegs} (h : SimdCalleeSaved rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 rb2 := by
  unfold SimdCalleeSaved at h ⊢; rw [h8, h9, h10, h11, h12, h13, h14, h15]; exact h

private theorem simd_call {rb0 rb1 rb2 rb3 : MachineRegs}
    (h : SimdCalleeSaved rb0 rb1) (hcs : CalleeSavedPreserved rb2 rb3)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl) (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl) (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl) (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl) (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    SimdCalleeSaved rb0 rb3 :=
  simdCalleeSaved_of_call (simd_eq h h8 h9 h10 h11 h12 h13 h14 h15) hcs

set_option hygiene false in
local macro "step_alloc_zeroed_forget" pa:term "," sa:term "," sz:term "," hsIn:ident ","
    hsOut:ident "," ptrName:ident "," hne:ident "," hbnd:ident : tactic =>
  `(tactic| (
    have hcall_az := hrt.rust_alloc_zeroed_ok m.Heap m.Block maxZeroReq $pa $sa callocStack
      hrt_ctx (hcalloc $pa $sa)
    sym_call hcall_az; have $hsOut := simd_call $hsIn hcs
    sym_branch hcbz
    · simp only [beq_iff_eq] at hcbz
      simp only [hcbz, ne_eq, not_true_eq_false, false_and]
      exact Reaches.mono_pre (by sep_frame : _ ⊢ ⌜False⌝ ∗ AtomSep.emp) (Reaches.pure_left False.elim)
    sym_bind_regs rb_az
    generalize hptr_eq : rb_az.x0 = $ptrName
    dsimp only [rb_az] at hptr_eq ⊢; clear rb_az; rw [hptr_eq]
    refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
      ⌜$ptrName ≠ 0#64 ∧ ($ptrName).toNat % 16 = 0 ∧
        ($ptrName).toNat + $sz ≤ USER_VA_LIMIT ∧ ($ptrName).toNat + $sz ≤ 2 ^ 64⌝ ∗ _) ?_
    refine Reaches.pure_left fun ⟨$hne, _, _, $hbnd⟩ => ?_
    refine reaches_forget_ptsTo $ptrName $sz (by sep_cancel; exact Entails.rfl)
      (by rw [List.length_replicate]; rfl) ?_))

/-- Steps `0x0524..0x05d4` (`coins_fill(32)` + `__rust_alloc_zeroed(2080)` +
`__rust_alloc_zeroed(32)` + `encapsulate1` argument setup), shared by both the `SampleNTT`
stuckness path and the terminating `HeaderReceived` path. -/
theorem header_received_to_05d4 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (F : ShaCompress) (m : MallocngIface onExit pl)
    (nextPtr : BitVec 64) (dqTape : Dfrac) (tape : List (BitVec 8))
    (pa0 sa0 calleeStack maxZeroReq callocStack : Nat)
    (rb0 rb : MachineRegs)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived spqrPolyApi (spqrAuthApi F))
    (R_frame : SepProp)
    (hpl : CliSpqrSendPlacement pl) (hctx : ctx ⊢ CliSpqrSendLoadedCtx pl)
    (hrt_ctx : ctx ⊢ RuntimeLoadedCtx pl) (hrt : RuntimeSatisfiesModule pl)
    (hmax_zero : 2080 ≤ maxZeroReq)
    (hcalloc : ∀ pa sa, AbiCallOk onExit (pl.symAddr "calloc") ctx
      (callocNonOomSpec m.Heap m.Block maxZeroReq pa sa callocStack))
    (hsp_eq : rb.sp = rb0.sp - 0x1f80#64) (hsp_al : rb0.sp.toNat % 16 = 0)
    (hsp_cap : 0x1f80 + calleeStack ≤ rb0.sp.toNat) (hsimd0 : SimdCalleeSaved rb0 rb)
    (hx24 : rb.x24 = (rb0.sp - 0x1f80#64) + 0x950#64)
    (hx26 : rb.x26 = (rb0.sp - 0x1f80#64) + 0x1260#64)
    (hx29 : rb.x29 = rb0.sp - 0x60#64) (hhdr_len : s.uc.hdr.length = 64)
    (hpa_req : headerReceivedStuckPhys ≤ pa0) (hsa_req : headerReceivedStuckSlots ≤ sa0)
    (hsn_80 : 80 ≤ calleeStack) (hsn_cz : Nat.max 48 callocStack ≤ calleeStack)
    {post : BitVec 64 → SepProp}
    (hk : ∀ (rb5d4 : MachineRegs) (esPtr ssPtr hdrPtr : BitVec 64) (hdrCap : Nat)
      (cap0 : Nat) (ptr0 : BitVec 64) (cap1 : Nat) (ptr1 : BitVec 64) (tail440 : List (BitVec 8)),
      let sp := rb0.sp - 0x1f80#64
      let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
      let (a0, a1, a2) := AuthHdrChunks cap0 ptr0 s.uc.auth.rootKey.length cap1 ptr1 s.uc.auth.macKey.length
      rb5d4.sp = sp → SimdCalleeSaved rb0 rb5d4 →
      rb5d4.x0 = hdrPtr → rb5d4.x1 = 64#64 → rb5d4.x2 = sp + 0x1d70#64 →
      rb5d4.x3 = esPtr → rb5d4.x4 = 2080#64 → rb5d4.x5 = ssPtr → rb5d4.x6 = 32#64 →
      rb5d4.x8 = sp + 0x1260#64 →
      rb5d4.x19 = rb.x19 → rb5d4.x20 = ssPtr → rb5d4.x21 = hdrPtr → rb5d4.x22 = s.uc.epoch →
      rb5d4.x24 = esPtr → rb5d4.x25 = BitVec.ofNat 64 hdrCap →
      rb5d4.x26 = sp + 0x1260#64 → rb5d4.x27 = 64#64 → rb5d4.x29 = rb0.sp - 0x60#64 →
      a0.length = 16 → a1.length = 16 → a2.length = 16 → tail440.length = 440 →
      64 ≤ hdrCap → hdrCap < 2 ^ 63 → hdrPtr ≠ 0#64 → hdrPtr.toNat + hdrCap ≤ 2 ^ 64 →
      esPtr ≠ 0#64 → esPtr.toNat + 2080 ≤ 2 ^ 64 →
      ssPtr ≠ 0#64 → ssPtr.toNat + 32 ≤ 2 ^ 64 →
      Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x05d4#64)
        (ctx ∗ regsOwn rb5d4 ∗ StackBelow sp calleeStack ∗
         ptsToU64 (sp + 0x950#64) .full 8#64 ∗
         ptsTo (sp + 0x958#64) .full a0 ∗ ptsTo (sp + 0x968#64) .full a1 ∗ ptsTo (sp + 0x978#64) .full a2 ∗
         ptsToU64 (sp + 0x988#64) .full (BitVec.ofNat 64 hdrCap) ∗
         ptsToU64 (sp + 0x990#64) .full hdrPtr ∗ ptsToU64 (sp + 0x998#64) .full 64#64 ∗
         ptsToU64 (sp + 0x9a0#64) .full s.uc.epoch ∗
         PolyDecoderOwn m.Block (sp + 0x9a8#64) .full s.receiving_ek ∗
         ptsTo (sp + 0xb38#64) .full tail440 ∗
         ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗
         ptsToU64 (sp + 0xfd8#64) .full s.uc.epoch ∗
         ptsToUninit (sp + 0xfe0#64) (0x1060 - 0xfe0) ∗
         ptsTo (sp + 0x1060#64) .full a0 ∗ ptsTo (sp + 0x1070#64) .full a1 ∗ ptsTo (sp + 0x1080#64) .full a2 ∗
         ptsToUninit (sp + 0x1090#64) (0x1260 - 0x1090) ∗
         ptsToUninit (sp + 0x1260#64) 961 ∗
         ptsToUninit (sp + 0x1621#64) (0x1be0 - 0x1621) ∗
         ptsToUninit (sp + 0x1be0#64) 32 ∗
         ptsToUninit (sp + 0x1c00#64) (0x1d70 - 0x1c00) ∗
         ptsTo (sp + 0x1d70#64) .full rand.toList ∗
         ptsToUninit (sp + 0x1d90#64) (0x1f20 - 0x1d90) ∗
         AuthHeapOwn m.Block s.uc.auth cap0 ptr0 cap1 ptr1 ∗
         ptsTo hdrPtr .full s.uc.hdr ∗ ptsToUninit (hdrPtr + 64#64) (hdrCap - 64) ∗ m.Block hdrPtr hdrCap ∗
         ptsToUninit esPtr 2080 ∗ m.Block esPtr 2080 ∗
         ptsToUninit ssPtr 32 ∗ m.Block ssPtr 32 ∗
         CoinsState pl dqTape (nextPtr + BitVec.ofNat 64 (min tape.length 32))
           (tape.drop (min tape.length 32)) ∗
         m.Heap (pa0 - mallocPhysCost 2080 - mallocPhysCost 32)
           (sa0 - mallocSlotsCost 2080 - mallocSlotsCost 32) ∗
         R_frame) post) :
    Reaches onExit (pl.atomAddr spqrSendCoinsAtom.id + 0x0524#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 0x1f80#64) calleeStack ∗
       StatesOwn m.Block ((rb0.sp - 0x1f80#64) + 0x950#64) .full (.headerReceived s) ∗
       ptsToUninit ((rb0.sp - 0x1f80#64) + 0xcf0#64) (0x1f20 - 0xcf0) ∗
       CoinsState pl dqTape nextPtr tape ∗ m.Heap pa0 sa0 ∗ R_frame) post := by
  set sp := rb0.sp - 0x1f80#64
  have hcode := ctx_send_code hctx
  have hsp_al16 : sp.toNat % 16 = 0 := by dsimp [sp]; bv_omega
  have _hv1 := hpl.no_veneers spqrSendCoinsAtom.id 0x0568
  have _hv2 := hpl.no_veneers spqrSendCoinsAtom.id 0x056c
  have _hv3 := hpl.no_veneers spqrSendCoinsAtom.id 0x0578
  have _hv4 := hpl.no_veneers spqrSendCoinsAtom.id 0x0584
  have _hv5 := hpl.no_veneers spqrSendCoinsAtom.id 0x0590
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢
    (∃ₛ tail440, ⌜(sp + 0x950#64).toNat + 0x3a0 ≤ 2 ^ 64 ∧ tail440.length = 440⌝ ∗
      ptsToU64 (sp + 0x950#64) .full 8#64 ∗
      (⌜(sp + 0x950#64 + 8#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
        AuthenticatorOwn m.Block (sp + 0x950#64 + 8#64) .full s.uc.auth ∗
        SpqrByteVecOwn m.Block ((sp + 0x950#64 + 8#64) + 0x30#64) .full s.uc.hdr ∗
        ptsToU64 ((sp + 0x950#64 + 8#64) + 0x48#64) .full s.uc.epoch) ∗
      PolyDecoderOwn m.Block (sp + 0x950#64 + 0x58#64) .full s.receiving_ek ∗
      ptsTo (sp + 0x950#64 + 0x1e8#64) .full tail440) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun tail440 => ?_
  rw [sepConj_assoc]; refine Reaches.pure_left fun ⟨_, htail440⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine Reaches.mono_pre (Entails.trans (by sep_frame; exact Entails.rfl : _ ⊢
    ⌜(sp + 0x958#64).toNat + 0x50 ≤ 2 ^ 64⌝ ∗
    AuthenticatorOwn m.Block (sp + 0x958#64) .full s.uc.auth ∗ _)
    (sepConj_mono Entails.rfl (sepConj_mono
      (authenticatorOwn_to_chunks m.Block (sp + 0x958#64) s.uc.auth) Entails.rfl))) ?_
  refine Reaches.pure_left fun _ => ?_
  iterate 4 (rw [sepExists_sepConj_left]; refine Reaches.exists_left fun _ => ?_)
  rename_i cap0 ptr0 cap1 ptr1; dsimp only; rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, ha0_len, ha1_len, ha2_len⟩ => ?_
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [show SpqrByteVecOwn m.Block (sp + 0x988#64) .full s.uc.hdr =
      RustVecU8Own m.Block (sp + 0x988#64) .full s.uc.hdr from rfl]
  unfold RustVecU8Own; simp only [↓reduceIte]
  refine Reaches.mono_pre (by sep_frame; exact Entails.rfl : _ ⊢ (∃ₛ hdrCap hdrPtr, _) ∗ _) ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun hdrCap => ?_
  rw [sepExists_sepConj_left]; refine Reaches.exists_left fun hdrPtr => ?_
  rw [sepConj_assoc]
  refine Reaches.pure_left fun ⟨_, hhdr_le_cap, hhdr_cap_lt, hhdr_ne, hhdr_bnd⟩ => ?_
  have hhdr_cap_ge : 64 ≤ hdrCap := by omega
  have hhdr_cap_ne0 : hdrCap ≠ 0 := by omega
  simp only [hhdr_cap_ne0, ↓reduceIte, hhdr_len, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show BitVec.ofNat 64 64 = 64#64 from rfl]
  have hcarve_cf0 : ptsToUninit (sp + 0xcf0#64) (0x1f20 - 0xcf0) =
      (ptsToUninit (sp + 0xcf0#64) (0xfd8 - 0xcf0) ∗ ptsToUninit (sp + 0xfd8#64) 8 ∗
       ptsToUninit (sp + 0xfe0#64) (0x1060 - 0xfe0) ∗ ptsToUninit (sp + 0x1060#64) 16 ∗
       ptsToUninit (sp + 0x1070#64) 16 ∗ ptsToUninit (sp + 0x1080#64) 16 ∗
       ptsToUninit (sp + 0x1090#64) (0x1260 - 0x1090) ∗ ptsToUninit (sp + 0x1260#64) 961 ∗
       ptsToUninit (sp + 0x1621#64) (0x1be0 - 0x1621) ∗ ptsToUninit (sp + 0x1be0#64) 16 ∗
       ptsToUninit (sp + 0x1bf0#64) 16 ∗ ptsToUninit (sp + 0x1c00#64) (0x1d70 - 0x1c00) ∗
       ptsToUninit (sp + 0x1d70#64) 16 ∗ ptsToUninit (sp + 0x1d80#64) 16 ∗
       ptsToUninit (sp + 0x1d90#64) (0x1f20 - 0x1d90)) := by
    conv => lhs; rw [show (0x1f20 - 0xcf0 : Nat) =
      (0xfd8 - 0xcf0) + (8 + ((0x1060 - 0xfe0) + (16 + (16 + (16 + ((0x1260 - 0x1090) +
        (961 + ((0x1be0 - 0x1621) + (16 + (16 + ((0x1d70 - 0x1c00) +
          (16 + (16 + (0x1f20 - 0x1d90)))))))))))))) by decide]
    repeat rw [ptsToUninit_add (by decide)]
    simp only [BitVec.add_assoc]; rfl
  rw [hcarve_cf0]
  refine reaches_materialize_pull (sp + 0xfd8#64) 8 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1060#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1070#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1080#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1be0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1bf0#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1d70#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  refine reaches_materialize_pull (sp + 0x1d80#64) 16 (by sep_cancel; exact Entails.rfl) fun _ _ => ?_
  have hrb_in :
      rb = { rb with sp := sp, x24 := sp + 0x950#64, x26 := sp + 0x1260#64, x29 := rb0.sp - 0x60#64 } := by
    cases rb; dsimp only [sp] at *; subst_vars; rfl
  rw [hrb_in]; clear hrb_in
  sym_steps
  rw [leBytes128_word128_exact ha0_len, leBytes128_word128_exact ha1_len,
      leBytes128_word128_exact ha2_len,
      show ptsTo (sp + 0xfd8#64) .full (leBytes64 s.uc.epoch) =
        ptsToU64 (sp + 0xfd8#64) .full s.uc.epoch from rfl]
  let z16 := leBytes128 0#128
  have hz32_join : (ptsTo (sp + 0x1be0#64) .full z16 ∗ ptsTo (sp + 0x1bf0#64) .full z16) =
      ptsTo (sp + 0x1be0#64) .full (List.replicate 32 0#8) := by
    have hz_len : z16.length = 16 := AtomSep.Pure.leBytes128_length 0#128
    rw [show List.replicate 32 (0#8 : BitVec 8) = z16 ++ z16 by decide,
        ptsTo_append (by rw [hz_len]; dsimp [sp]; bv_omega), hz_len,
        show sp + 0x1be0#64 + BitVec.ofNat 64 16 = sp + 0x1bf0#64 by bv_omega]
  sep_rw [Entails.of_eq hz32_join]
  have _ : (sp + 0x1be0#64).toNat + 32 ≤ 2 ^ 64 := by dsimp [sp]; bv_omega
  sym_call (ctx_coins_fill_drop_ok (onExit := onExit) dqTape (sp + 0x1be0#64) nextPtr
    (List.replicate 32 0#8) tape hpl hctx)
  have hs1 := simd_call hsimd0 hcs
  have hcall_na := hrt.rust_no_alloc_shim_ok (onExit := onExit) hrt_ctx
  sym_call hcall_na; have hs2 := simd_call hs1 hcs
  sym_steps
  unfold headerReceivedStuckPhys at hpa_req; unfold headerReceivedStuckSlots at hsa_req
  step_alloc_zeroed_forget pa0, sa0, 2080, hs2, hs3, esPtr, hes_ne, hes_bnd1
  sym_steps
  sym_call hcall_na; have hs4 := simd_call hs3 hcs
  sym_steps
  step_alloc_zeroed_forget (pa0 - mallocPhysCost 2080), (sa0 - mallocSlotsCost 2080), 32,
    hs4, hs5, ssPtr, hss_ne, hss_bnd1
  let rand : List.Vector (BitVec 8) 32 := ⟨(coinsDraw tape 32).1, coinsDraw_fst_length tape 32⟩
  obtain ⟨r0, r1, hr0, hr1, hrand_cat⟩ :
      ∃ r0 r1 : List (BitVec 8), r0.length = 16 ∧ r1.length = 16 ∧ rand.toList = r0 ++ r1 :=
    ⟨rand.toList.take 16, rand.toList.drop 16, by simp, by simp,
      (List.take_append_drop 16 rand.toList).symm⟩
  have hrand_split : ptsTo (sp + 0x1be0#64) .full (coinsDraw tape 32).1 =
      (ptsTo (sp + 0x1be0#64) .full r0 ∗ ptsTo (sp + 0x1bf0#64) .full r1) := by
    change ptsTo (sp + 0x1be0#64) .full rand.toList = _
    conv => lhs; rw [hrand_cat]
    rw [ptsTo_append (by rw [hr0, hr1]; dsimp [sp]; bv_omega), hr0,
        show sp + 0x1be0#64 + BitVec.ofNat 64 16 = sp + 0x1bf0#64 by bv_omega]
  sep_rw [Entails.of_eq hrand_split]
  sym_steps
  rw [leBytes128_word128_exact hr0, leBytes128_word128_exact hr1]
  refine reaches_forget_ptsTo (sp + 0x1be0#64) 16 (by sep_cancel; exact Entails.rfl) hr0 ?_
  refine reaches_forget_ptsTo (sp + 0x1bf0#64) 16 (by sep_cancel; exact Entails.rfl) hr1 ?_
  have hm_1be0 : (ptsToUninit (sp + 0x1be0#64) 16 ∗ ptsToUninit (sp + 0x1bf0#64) 16) =
      ptsToUninit (sp + 0x1be0#64) 32 := by
    symm; rw [ptsToUninit_add (m := 16) (n := 16) (by decide),
      show (sp + 0x1be0#64) + BitVec.ofNat 64 16 = sp + 0x1bf0#64 by bv_omega]
  sep_rw [Entails.of_eq hm_1be0]
  have hrand_1d70 : (ptsTo (sp + 0x1d70#64) .full r0 ∗ ptsTo (sp + 0x1d80#64) .full r1) =
      ptsTo (sp + 0x1d70#64) .full rand.toList := by
    conv => rhs; rw [hrand_cat]
    rw [ptsTo_append (by rw [hr0, hr1]; dsimp [sp]; bv_omega), hr0,
        show sp + 0x1d70#64 + BitVec.ofNat 64 16 = sp + 0x1d80#64 by bv_omega]
  sep_rw [Entails.of_eq hrand_1d70]
  sym_bind_regs rb5d4
  refine Reaches.mono_pre (by sep_perm) (hk rb5d4 esPtr ssPtr hdrPtr hdrCap cap0 ptr0 cap1 ptr1 tail440
    rfl (by dsimp [rb5d4]; exact simd_eq hs5)
    rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ha0_len ha1_len ha2_len htail440 hhdr_cap_ge hhdr_cap_lt hhdr_ne hhdr_bnd
    hes_ne hes_bnd1 hss_ne hss_bnd1)

end LibsignalBinary.Proofs.Cli.SpqrSendArmHeaderReceived1
