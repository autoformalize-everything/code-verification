/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflow
public import VerifiedLibraries.RustStd.Proofs.Io.StdinInit
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinCoreWpV4
import VerifiedLibraries.RustStd.Proofs.Io.StdinLockV4

/-!
# Buffered `StdinLock` Operations (`VerifiedLibraries.RustStd.Proofs.Io.StdinBuf`)

Verifies the buffered standard-input lock and `BufRead` entry points over
`m : MallocngIface onExit pl`:
1. Shared byte-slice and stack-alignment lemmas (`stdio_*`).
2. Locked and unlocked `stdin::INSTANCE` predicates (`StdinLockedHdr`, `StdinLockedEmptyAt`,
   `StdinInstanceUnlocked`, and `stdinInstanceReady_entails_unlocked`).
3. `Stdin::lock` (`stdinLockSpec`, `stdin_lock_atom_ok`, `stdin_lock_sym_ok`).
4. `<StdinLock as BufRead>::fill_buf` (`stdinFillBufSpec`, `stdin_fill_buf_atom_ok`,
   `stdin_fill_buf_sym_ok`).
5. `<StdinLock as BufRead>::consume` (`stdinConsumeFullSpec`, `stdin_consume_full_atom_ok`,
   `stdin_consume_full_sym_ok`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng VerifiedLibraries.MuslRust
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

abbrev stdinLockSym : String :=
  "_RNvMs1_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5Stdin4lock"

abbrev stdinLockAtom : CodeAtom :=
  rNvMs1_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5Stdin4lockAtom

abbrev stdinFillBufSym : String :=
  "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_buf"

abbrev stdinFillBufAtom : CodeAtom :=
  rNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_bufAtom

abbrev stdinConsumeSym : String :=
  "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consume"

abbrev stdinConsumeAtom : CodeAtom :=
  rNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consumeAtom

/-! ## 1. Shared Byte-Slice & Stack-Alignment Helpers -/

theorem stdio_readSlice16_word0 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_zero]

theorem stdio_readSlice16_word8 (a b : BitVec 64) :
    word64OfBytesLE (AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  rw [show AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b from
    List.take_of_length_le (by simp [leBytes64]), word64OfBytesLE_append_leBytes64_eight]
  exact (List.append_nil (leBytes64 b)) ▸ word64OfBytesLE_append_leBytes64_zero b []

theorem stdio_sp_sub_aligned {sp : BitVec 64} (n : Nat)
    (hn16 : n % 16 = 0) (hsp : sp.toNat % 16 = 0) (hcap : n ≤ sp.toNat) (hn_lt : n < 2 ^ 64) :
    (sp - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  let M := 2 ^ 64; have hn_M : n < M := hn_lt
  have hno : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn_M
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hno]; exact hcap)), hno]; omega

theorem stdio_uninit_of_ptsTo_left {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post :=
  Reaches.bupd_left (Entails.trans hperm (Entails.trans
    (sepConj_mono_left R (hlen ▸ ptsTo_uninit_of_full addr bs)) (bupd_frame_r _ R))) h

theorem stdio_split_u64_pair_zero (addr v1 v2 : BitVec 64) :
    ptsTo addr .full (leBytes64 v1 ++ leBytes64 v2) =
      (ptsToU64 addr .full v1 ∗ ptsToU64 (addr + 8#64) .full v2) := by
  have hbnd : (leBytes64 v1).length + (leBytes64 v2).length ≤ 2 ^ 64 := by
    have : (leBytes64 v1).length = 8 := rfl; have : (leBytes64 v2).length = 8 := rfl; omega
  rw [ptsTo_append hbnd, show BitVec.ofNat 64 (leBytes64 v1).length = 8#64 from rfl]; rfl

/-! ## 2. Locked & Unlocked `stdin::INSTANCE` Spatial Predicates -/

/-- Locked `stdin::INSTANCE` header at `stdinInstanceAddr pl` (`mutex = 1#32`, `Once = COMPLETE`)
    with buffer pointer `bufPtr` (`8192` B `m.Block`) and indices `pos ≤ filled ≤ 8192`. -/
@[expose] def StdinLockedHdr {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) (pos filled : Nat) : SepProp :=
  let base := stdinInstanceAddr pl
  ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
    bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
    bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
    pos ≤ filled ∧ filled ≤ 8192⌝ ∗
  ptsToU32 base .full 1#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
  ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
  ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
  ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 pos) ∗
  ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 filled) ∗
  ptsToU8 (base + 40#64) .full 0#8 ∗ ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
  m.Block bufPtr 8192 ∗
  ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
  ptsTo (base + 52#64) .full (List.replicate 4 0#8)

/-- Locked `stdin::INSTANCE` whose `BufReader` window is empty (`pos = filled ≤ 8192`), with full
    8192-byte uninitialized buffer ownership ready for `read`. -/
@[expose] def StdinLockedEmptyAt {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (bufPtr : BitVec 64) : SepProp :=
  ∃ₛ n : Nat, StdinLockedHdr pl m bufPtr n n ∗ ptsToUninit bufPtr 8192

/-- Unlocked `stdin::INSTANCE` after `StdinLock` drop, generalizing `StdinInstanceReady` to allow
    any `pos ≤ filled ≤ 8192` left behind after buffered reading. -/
@[expose] def StdinInstanceUnlocked {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) : SepProp :=
  let base := stdinInstanceAddr pl
  ∃ₛ (bufPtr : BitVec 64) (pos filled : Nat),
    ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
      bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
      pos ≤ filled ∧ filled ≤ 8192⌝ ∗
    ptsToU32 base .full 0#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
    ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
    ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
    ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 pos) ∗
    ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 filled) ∗
    ptsToU8 (base + 40#64) .full 0#8 ∗ ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
    ptsToUninit bufPtr 8192 ∗ m.Block bufPtr 8192 ∗
    ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
    ptsTo (base + 52#64) .full (List.replicate 4 0#8)

theorem stdinInstanceReady_entails_unlocked {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (m : MallocngIface onExit pl) :
    StdinInstanceReady pl m ⊢ StdinInstanceUnlocked pl m := by
  unfold StdinInstanceReady StdinPayloadReady StdinInstanceUnlocked
  dsimp only [Pure.STDIN_BUF_CAP]
  simp only [sepExists_sepConj_left]
  refine sepExists_elim fun bufPtr => ?_
  refine Entails.trans ?_ (sepExists_intro _ bufPtr)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  have hfront : ∀ {A B C : SepProp} {φ : Prop},
      ((⌜φ⌝ ∗ A) ∗ B ∗ C) = (⌜φ⌝ ∗ A ∗ B ∗ C) := fun {_ _ _ _} => by simp only [sepConj_assoc]
  rw [hfront]
  refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ => ?_
  refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, by omega, by omega⟩ ?_
  sep_cancel

theorem stdin_field_aligns {base : BitVec 64}
    (hal : base.toNat % 8 = 0) (hbnd : base.toNat + 56 ≤ 2 ^ 48) :
    base.toNat % 4 = 0 ∧
    (base + 8#64).toNat % 8 = 0 ∧
    (base + 16#64).toNat % 8 = 0 ∧
    (base + 24#64).toNat % 8 = 0 ∧
    (base + 32#64).toNat % 8 = 0 ∧
    (base + 24#64).toNat + 16 ≤ 2 ^ 64 := by
  have h48 : (2 : Nat) ^ 48 ≤ 2 ^ 64 := by decide
  have ha (k : Nat) (hk : (BitVec.ofNat 64 k).toNat = k) (hle : k ≤ 48) :
      (base + BitVec.ofNat 64 k).toNat = base.toNat + k := by
    rw [BitVec.toNat_add, hk]; exact Nat.mod_eq_of_lt (by omega)
  rw [ha 8 rfl (by decide), ha 16 rfl (by decide), ha 24 rfl (by decide), ha 32 rfl (by decide)]
  omega

/-! ## 3. `Stdin::lock`, `StdinLock::fill_buf`, & `StdinLock::consume` -/

/-- Contract for `Stdin::lock` (`stdinLockAtom`) from `StdinInstanceReady pl m`. -/
@[expose] def stdinLockSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (stdinPtr : BitVec 64)
    (dqPtr dqLse dqPanic : Dfrac) (lseFlag : BitVec 8) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜rb.x0 = stdinPtr ∧ stdinPtr.toNat % 8 = 0⌝ ∗ ptsToU64 stdinPtr dqPtr (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗ StdinInstanceReady pl m
  post := fun _ rb' =>
    ⌜rb'.x0 = stdinInstanceAddr pl ∧ rb'.x1.truncate 32 = 0#32⌝ ∗
    ptsToU64 stdinPtr dqPtr (stdinInstanceAddr pl) ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
    ∃ₛ bufPtr : BitVec 64, StdinLockedEmptyAt pl m bufPtr

#derive_abi_frames stdinLockSpec

private theorem stdinLock_wp
    (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (stdinPtr base gotAddr panicAddr : BitVec 64)
    (dqPtr dqPanic : Dfrac) (casSpec : V4CallSpec SepProp) (casPreRest casPostRest frame : SepProp)
    (post tailPost : List Val → SepProp)
    (hSym1 : envCtx.symAddr 1 = gotAddr)
    (hCasCall : envCtx.calls 0 (ccId_gpr 3 1) casSpec)
    (hCasPre : casPreRest ⊢ casSpec.pre [.int .w64 0#64, .int .w64 1#64, .int .w64 base])
    (hCasPost : ∀ rv, casSpec.post [.int .w64 0#64, .int .w64 1#64, .int .w64 base] rv ⊢
      ⌜rv = [.int .w64 0#64]⌝ ∗ casPostRest)
    (hPost :
      (ptsToU64 stdinPtr dqPtr base ∗
       ptsTo gotAddr .discarded (Arm64.Obj.bytesLE 8 panicAddr) ∗
       ptsToU64 panicAddr dqPanic 0#64 ∗
       ptsToU8 (base + 4#64) .full 0#8 ∗
       casPostRest ∗ frame) ⊢ post [.int .w64 base, .int .w64 0#64]) :
    (ptsToU64 stdinPtr dqPtr base ∗
     ptsTo gotAddr .discarded (Arm64.Obj.bytesLE 8 panicAddr) ∗
     ptsToU64 panicAddr dqPanic 0#64 ∗
     ptsToU8 (base + 4#64) .full 0#8 ∗
     casPreRest ∗ frame) ⊢
    wpFnTerm arm64V4Arch .erased envCtx cfg stdinLock_l2 ab post tailPost onExit
      [.int .w64 stdinPtr] := by
  unfold wpFnTerm
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 stdinPtr] _
  -- Block 0: load base from stdinPtr, call __aarch64_cas4_acq(0, 1, base), check rv == 0
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ stdinPtr dqPtr
    (leBytes64 base) (.int .w64 base) rfl rfl (decodeLE_leBytes64 base)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  let F0 : SepProp :=
    ptsToU64 stdinPtr dqPtr base ∗
    ptsTo gotAddr .discarded (Arm64.Obj.bytesLE 8 panicAddr) ∗
    ptsToU64 panicAddr dqPanic 0#64 ∗
    ptsToU8 (base + 4#64) .full 0#8 ∗ frame
  refine wpOps_call_at envCtx cfg ab onExit 0 16 [4, 2, 8] _ _ _ casSpec _ F0
    [.int .w64 0#64, .int .w64 1#64, .int .w64 base] (by simp [envGetList, envGet]) hCasCall
    (Entails.trans (by dsimp only [F0]; sep_cancel) (sepConj_mono_left F0 hCasPre)) ?_
  intro rvCas
  refine Entails.trans (sepConj_mono_right F0 (hCasPost rvCas)) ?_
  rw [sepConj_comm F0, sepConj_assoc]
  refine pure_sepConj_elim_left fun hrvCas => ?_
  subst hrvCas
  change _ ⊢ wpOps _ _ _ _ _ _ _ (.int .w64 0#64 :: _) _
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 1 [.int .w64 base]
  -- Block 1: load panicAddr from GOT, load 0 from panicAddr, check masked != 0 (false)
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 base] _
  refine wpOps_pure_step envCtx cfg ab onExit _ _ _ _ _ _ (.int .w64 gotAddr)
    (by change Val.int .w64 (envCtx.symAddr 1 + BitVec.ofInt 64 0) = Val.int .w64 gotAddr
        rw [hSym1]; simp) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ gotAddr .discarded
    (Arm64.Obj.bytesLE 8 panicAddr) (.int .w64 panicAddr) rfl
    (by rw [← AtomSep.Pure.leBytes64_eq_bytesLE]; rfl)
    (by rw [← AtomSep.Pure.leBytes64_eq_bytesLE]; exact decodeLE_leBytes64 panicAddr)
    (by dsimp only [F0]; sep_frame; exact Entails.rfl) ?_
  refine wpOps_load_at envCtx cfg ab onExit .w64 0 _ _ _ _ _ panicAddr dqPanic
    (leBytes64 0#64) (.int .w64 0#64) rfl rfl (decodeLE_leBytes64 0#64)
    (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_condBr_false_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpBlockTerm _ _ _ _ _ _ _ _ _ 2 [.int .w64 base]
  -- Block 2: load poison byte at base+4, return (base, 0)
  refine wpBlockTerm_enter_erased (A := arm64V4Arch) rfl ?_
  change _ ⊢ wpOps _ _ _ _ _ _ _ [.int .w64 base] _
  wp_erased_pure
  refine wpOps_load_at envCtx cfg ab onExit .w8 0 _ _ _ _ _ (base + 4#64) .full
    [0#8] (.int .w8 0#8) rfl rfl (decodeLE_u8 0#8) (by sep_frame; exact Entails.rfl) ?_
  wp_erased_pure
  refine wpOps_nil_erased (A := arm64V4Arch) ?_
  refine wpTerm_ret_erased (A := arm64V4Arch) ?_
  dsimp only [envGetList, List.map, envGet, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [BitVec.zero_or]
  refine Entails.trans ?_ hPost
  change _ ⊢ _
  sep_cancel

theorem stdin_lock_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (stdinPtr : BitVec 64)
    (dqPtr dqLse dqPanic : Dfrac) (lseFlag : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded stdinLockAtom pl)
    (hven_cas : pl.veneerAt stdinLockAtom.id 0x1c = none)
    (hgot_panic : ctx ⊢ GotSlotFrozen pl (.sym globalPanicCountSym false))
    (_hpanic_al : (pl.symAddr globalPanicCountSym).toNat % 8 = 0)
    (hcas4 : AbiCallOk onExit (pl.symAddr "__aarch64_cas4_acq") ctx
      (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32)) :
    AbiCallOk onExit (pl.atomAddr stdinLockAtom.id) ctx
      (stdinLockSpec pl m stdinPtr dqPtr dqLse dqPanic lseFlag) := by
  let base := stdinInstanceAddr pl
  let gotProp := GotSlotFrozen pl (.sym globalPanicCountSym false)
  let casV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      let a2 := (args.getD 2 (.int .w64 0#64)).as64
      ⌜a2.toNat % 4 = 0⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 a2 .full 0#32
    post := fun args rv =>
      let a0 := (args.getD 0 (.int .w64 0#64)).as64
      let a1 := (args.getD 1 (.int .w64 0#64)).as64
      let a2 := (args.getD 2 (.int .w64 0#64)).as64
      ⌜rv = [.int .w64 0#64]⌝ ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU32 a2 .full (if (0#32 == a0.truncate 32) then a1.truncate 32 else 0#32)
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 1 then pl.gotSlot (.sym globalPanicCountSym false) else 0#64
    calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = casV4
    callsInd := fun _ _ _ => False
  }
  have hLower := stdinLock_lower_l2 (onExit := onExit) (envCtx := envCtx) hcode hven_cas
    ⟨by simp [envCtx, stdinLockPanicSymV4, globalPanicCountSym], hgot_panic⟩
    (fun spec ⟨_, _, hsp⟩ => by
      subst hsp
      refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
        rfl (Nat.le_refl _)
        (fun rb => by
          change casV4.pre [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] ⊢
            (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32).pre rb
          dsimp only [casV4, aarch64Cas4AcqSpec, List.getD, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD, Val.as64]
          exact Entails.rfl)
        (fun rb rb' => by
          change (aarch64Cas4AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#32).post rb rb' ⊢
            casV4.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
          dsimp only [aarch64Cas4AcqSpec, casV4, List.getD, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD, Val.as64]
          refine pure_sepConj_elim_left fun hr0 => ?_
          have h0 : rb'.x0 = 0#64 := hr0.1
          exact pure_sepConj_intro_left (by rw [h0]) Entails.rfl) hcas4⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 1 2
    pre := fun args =>
      ⌜args = [.int .w64 stdinPtr]⌝ ∗
      gotProp ∗
      ptsToU64 stdinPtr dqPtr base ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
      StdinInstanceReady pl m
    post := fun _ rets =>
      ⌜rets = [.int .w64 base, .int .w64 0#64]⌝ ∗
      gotProp ∗
      ptsToU64 stdinPtr dqPtr base ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
      ∃ₛ bufPtr : BitVec 64, StdinLockedEmptyAt pl m bufPtr
  }
  have hWithGot : AbiCallOk onExit (pl.atomAddr stdinLockAtom.id) ctx
      (AbiSpec.withPersCtx gotProp (stdinLockSpec pl m stdinPtr dqPtr dqLse dqPanic lseFlag)) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
      (v4Spec := v4Spec) (Nat.le_refl _)
      (fun rb => by
        change (gotProp ∗ (stdinLockSpec pl m stdinPtr dqPtr dqLse dqPanic lseFlag).pre rb) ⊢
          v4Spec.pre [.int .w64 rb.x0]
        dsimp only [stdinLockSpec, v4Spec]
        rw [sepConj_comm gotProp, sepConj_assoc]
        refine pure_sepConj_elim_left fun ⟨hx0, _⟩ => ?_
        refine pure_sepConj_intro_left (by rw [hx0]) ?_
        sep_cancel)
      (fun rb rb' => by
        change v4Spec.post [.int .w64 rb.x0] [.int .w64 rb'.x0, .int .w64 rb'.x1] ⊢
          (stdinLockSpec pl m stdinPtr dqPtr dqLse dqPanic lseFlag).post rb rb'
        dsimp only [v4Spec, stdinLockSpec]
        refine pure_sepConj_elim_left fun hr => ?_
        have h0 : rb'.x0 = base := by have h := congrArg (fun l => l[0]?) hr; simpa using h
        have h1 : rb'.x1 = 0#64 := by have h := congrArg (fun l => l[1]?) hr; simpa using h
        have h1t : rb'.x1.truncate 32 = 0#32 := by rw [h1]; rfl
        refine pure_sepConj_intro_left ⟨h0, h1t⟩ ?_
        sep_cancel)
      hLower
      (fun args ab => by
        change (v4Spec.pre args ∗ emp) ⊢
          wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdinLock_l2 ab
            (fun rets => |==> (emp ∗ v4Spec.post args rets)) _ _ args
        dsimp only [v4Spec, gotProp, GotSlotFrozen, LinkPlacement.targetBase,
          StdinInstanceReady, StdinPayloadReady]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        refine sepExists_elim fun bufPtr => ?_
        refine Entails.trans (by sep_cancel :
          ((⌜args = [.int .w64 stdinPtr]⌝ ∗
            ptsTo (pl.gotSlot (.sym globalPanicCountSym false)) .discarded
              (Arm64.Obj.bytesLE 8 (pl.symAddr globalPanicCountSym)) ∗
            ptsToU64 stdinPtr dqPtr base ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
            ((⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
                bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
                bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
              ptsToU32 base .full 0#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
              ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
              ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
              ptsToU64 (base + 24#64) .full 0#64 ∗ ptsToU64 (base + 32#64) .full 0#64 ∗
              ptsToU8 (base + 40#64) .full 0#8 ∗
              ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
              ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗ m.Block bufPtr Pure.STDIN_BUF_CAP) ∗
             ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
             ptsTo (base + 52#64) .full (List.replicate 4 0#8))) ∗ emp) ⊢
          ⌜args = [.int .w64 stdinPtr]⌝ ∗
          ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
            bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + Pure.STDIN_BUF_CAP ≤ 2 ^ 64⌝ ∗
          (ptsToU64 stdinPtr dqPtr base ∗
           ptsTo (pl.gotSlot (.sym globalPanicCountSym false)) .discarded
             (Arm64.Obj.bytesLE 8 (pl.symAddr globalPanicCountSym)) ∗
           ptsToU64 (pl.symAddr globalPanicCountSym) dqPanic 0#64 ∗
           ptsToU8 (base + 4#64) .full 0#8 ∗
           (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            ptsToU32 base .full 0#32) ∗
           (ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
            ptsToU64 (base + 24#64) .full 0#64 ∗ ptsToU64 (base + 32#64) .full 0#64 ∗
            ptsToU8 (base + 40#64) .full 0#8 ∗
            ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
            ptsToUninit bufPtr Pure.STDIN_BUF_CAP ∗ m.Block bufPtr Pure.STDIN_BUF_CAP ∗
            ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
            ptsTo (base + 52#64) .full (List.replicate 4 0#8)))) ?_
        refine pure_sepConj_elim_left fun hargs => pure_sepConj_elim_left
          fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
        subst hargs
        have ⟨hbase_al4, _, _, _, _, _⟩ := stdin_field_aligns hbase_al hbase_bnd
        exact stdinLock_wp envCtx { tlsBase := 0#64 } ab _ stdinPtr base
          (pl.gotSlot (.sym globalPanicCountSym false)) (pl.symAddr globalPanicCountSym)
          dqPtr dqPanic casV4 _
          (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ ptsToU32 base .full 1#32)
          _ _ _ (by simp [envCtx]) ⟨rfl, rfl, rfl⟩
          (by
            dsimp only [casV4, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
              Option.getD, Val.as64]
            exact pure_sepConj_intro_left hbase_al4 Entails.rfl)
          (fun _ => Entails.rfl)
          (by
            refine Entails.trans ?_ (bupd_intro _)
            dsimp only [Pure.STDIN_BUF_CAP] at hbuf_va hbuf_64 ⊢
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            dsimp only [StdinLockedEmptyAt, StdinLockedHdr]
            simp only [sepExists_sepConj_right]
            refine Entails.trans ?_ (sepExists_intro _ 0)
            sep_cancel
            exact ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64,
              by omega, by omega⟩))
  have hctx_got : ctx ⊢ ctx ∗ gotProp :=
    Entails.trans (by sep_cancel : ctx ⊢ ctx ∗ ctx) (sepConj_mono_right ctx hgot_panic)
  exact AbiCallOk.mono_ctx hctx_got (AbiCallOk.absorb_pers_ctx hWithGot)

#derive_fn_specs sym "_RNvMs1_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_5Stdin4lock"
  from stdin_lock_atom_ok as stdin_lock_sym_ok

/-- Contract for `<StdinLock as BufRead>::fill_buf` when the buffered window is empty (`pos = filled`). -/
@[expose] def stdinFillBufSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (lockPtr sretPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (rem : List (BitVec 8)) : AbiSpec where
  stackNeed := 96
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x8 = sretPtr ∧
      lockPtr.toNat % 8 = 0 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    ptsToUninit sretPtr 16 ∗
    StdinLockedEmptyAt pl m bufPtr ∗
    stdinStream rem
  post := fun _ _ =>
    let chunk := rem.take 8192
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    ptsToU64 sretPtr .full bufPtr ∗
    ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 chunk.length) ∗
    StdinLockedHdr pl m bufPtr 0 chunk.length ∗
    ptsTo bufPtr .full chunk ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length) ∗
    stdinStream (rem.drop 8192)

#derive_abi_frames stdinFillBufSpec

theorem stdin_fill_buf_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (lockPtr sretPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (rem : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdinFillBufAtom pl)
    (hven_read : pl.veneerAt stdinFillBufAtom.id 0x50 = none)
    (hread : AbiCallOk onExit (pl.symAddr "read") ctx (muslStdinReadSpec rem)) :
    AbiCallOk onExit (pl.atomAddr stdinFillBufAtom.id) ctx
      (stdinFillBufSpec pl m lockPtr sretPtr bufPtr dqLock rem) := by
  let base := stdinInstanceAddr pl
  let chunk := rem.take 8192
  have hchunk_le : chunk.length ≤ 8192 := by dsimp only [chunk]; rw [List.length_take]; omega
  let readV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ⌜args = [.int .w64 0#64, .int .w64 bufPtr, .int .w64 8192#64] ∧
        bufPtr.toNat + 8192 ≤ USER_VA_LIMIT⌝ ∗
      ptsToUninit bufPtr 8192 ∗ stdinStream rem
    post := fun args rv =>
      let b := (args.getD 1 (.int .w64 0#64)).as64
      let c := (args.getD 2 (.int .w64 0#64)).as64
      let eff := min c.toNat MAX_RW_COUNT
      let ch := rem.take eff
      ⌜rv = [.int .w64 (BitVec.ofNat 64 ch.length)]⌝ ∗
      ptsTo b .full ch ∗
      ptsToUninit (b + BitVec.ofNat 64 ch.length) (c.toNat - ch.length) ∗
      stdinStream (rem.drop eff)
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = readV4
    callsInd := fun _ _ _ => False
  }
  have hLower := stdinFillBuf_lower_l2 (onExit := onExit) (envCtx := envCtx) hcode hven_read
    (fun spec ⟨_, _, hsp⟩ => by
      subst hsp
      refine ⟨rfl, fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 32) (flavor := .sysv)
        rfl (Nat.le_refl _)
        (fun rb => by
          change (⌜([.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] : List Val) =
            [.int .w64 0#64, .int .w64 bufPtr, .int .w64 8192#64] ∧
            bufPtr.toNat + 8192 ≤ USER_VA_LIMIT⌝ ∗ _) ⊢ _
          refine pure_sepConj_elim_left fun ⟨hargs, hva⟩ => ?_
          have h0 : rb.x0 = 0#64 := by have h := congrArg (fun l => l[0]?) hargs; simpa using h
          have h1 : rb.x1 = bufPtr := by have h := congrArg (fun l => l[1]?) hargs; simpa using h
          have h2 : rb.x2 = 8192#64 := by have h := congrArg (fun l => l[2]?) hargs; simpa using h
          dsimp only [muslStdinReadSpec]; rw [h0, h1, h2]
          refine pure_sepConj_intro_left ⟨rfl, by decide, fun h => absurd h (by decide)⟩ Entails.rfl)
        (fun rb rb' => by
          change (muslStdinReadSpec rem).post rb rb' ⊢
            readV4.post [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] [.int .w64 rb'.x0]
          dsimp only [muslStdinReadSpec, readV4, List.getD, List.getElem?_cons_succ,
            List.getElem?_cons_zero, Option.getD, Val.as64]
          refine pure_sepConj_elim_left fun hr0 => ?_
          exact pure_sepConj_intro_left (by rw [hr0]) Entails.rfl) hread⟩)
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_sret 1
    pre := fun args =>
      ⌜args = [.int .w64 lockPtr, .int .w64 sretPtr]⌝ ∗
      ptsToU64 lockPtr dqLock base ∗
      ptsToUninit sretPtr 16 ∗
      StdinLockedEmptyAt pl m bufPtr ∗
      stdinStream rem
    post := fun _ _ =>
      ptsToU64 lockPtr dqLock base ∗
      ptsToU64 sretPtr .full bufPtr ∗
      ptsToU64 (sretPtr + 8#64) .full (BitVec.ofNat 64 chunk.length) ∗
      StdinLockedHdr pl m bufPtr 0 chunk.length ∗
      ptsTo bufPtr .full chunk ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length) ∗
      stdinStream (rem.drop 8192)
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      change (stdinFillBufSpec pl m lockPtr sretPtr bufPtr dqLock rem).pre rb ⊢
        v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x8]
      dsimp only [stdinFillBufSpec, v4Spec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx8, _, _, _⟩ => ?_
      exact pure_sepConj_intro_left (by rw [hx0, hx8]) Entails.rfl)
    (fun _ _ => Entails.rfl)
    hLower
    (fun args ab => by
      change (v4Spec.pre args ∗ emp) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdinFillBuf_l2 ab
          (fun _ => |==> (emp ∗ v4Spec.post args [])) _ _ args
      dsimp only [v4Spec, StdinLockedEmptyAt, StdinLockedHdr]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      refine sepExists_elim fun n => ?_
      refine Entails.trans (by sep_cancel :
        ((⌜args = [.int .w64 lockPtr, .int .w64 sretPtr]⌝ ∗
          ptsToU64 lockPtr dqLock base ∗ ptsToUninit sretPtr 16 ∗
          ((⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
              bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
              bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
              n ≤ n ∧ n ≤ 8192⌝ ∗
            ptsToU32 base .full 1#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
            ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
            ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 n) ∗
            ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 n) ∗
            ptsToU8 (base + 40#64) .full 0#8 ∗
            ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
            m.Block bufPtr 8192 ∗
            ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
            ptsTo (base + 52#64) .full (List.replicate 4 0#8)) ∗
           ptsToUninit bufPtr 8192) ∗
          stdinStream rem) ∗ emp) ⊢
        ⌜args = [.int .w64 lockPtr, .int .w64 sretPtr]⌝ ∗
        ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
          n ≤ n ∧ n ≤ 8192⌝ ∗
        (ptsToU64 lockPtr dqLock base ∗ ptsToUninit sretPtr 16 ∗
         ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
         ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 n) ∗
         ptsToU8 (base + 40#64) .full 0#8 ∗ ptsToUninit bufPtr 8192 ∗ stdinStream rem ∗
         (ptsToU32 base .full 1#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
          ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
          ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
          m.Block bufPtr 8192 ∗
          ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
          ptsTo (base + 52#64) .full (List.replicate 4 0#8)))) ?_
      refine pure_sepConj_elim_left fun hargs => pure_sepConj_elim_left
        fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, _, _⟩ => ?_
      subst hargs
      exact stdinFillBuf_wp envCtx { tlsBase := 0#64 } ab _ lockPtr sretPtr base bufPtr dqLock n rem
        readV4 _ _ _ ⟨rfl, rfl, rfl⟩
        (pure_sepConj_intro_left ⟨rfl, hbuf_va⟩ Entails.rfl)
        (fun _ => Entails.rfl)
        (by
          refine Entails.trans ?_ (bupd_intro _)
          dsimp only [chunk]
          sep_cancel
          exact ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64,
            by omega, hchunk_le⟩))

#derive_fn_specs sym "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead8fill_buf"
  from stdin_fill_buf_atom_ok as stdin_fill_buf_sym_ok

/-- Contract for `<StdinLock as BufRead>::consume(chunk.length)` consuming the entire filled chunk. -/
@[expose] def stdinConsumeFullSpec {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    (m : MallocngIface onExit pl) (lockPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (chunk : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧ rb.x1 = BitVec.ofNat 64 chunk.length ∧ lockPtr.toNat % 8 = 0⌝ ∗
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    StdinLockedHdr pl m bufPtr 0 chunk.length ∗
    ptsTo bufPtr .full chunk ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)
  post := fun _ _ =>
    ptsToU64 lockPtr dqLock (stdinInstanceAddr pl) ∗
    StdinLockedEmptyAt pl m bufPtr

#derive_abi_frames stdinConsumeFullSpec

theorem stdin_consume_full_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (m : MallocngIface onExit pl) (lockPtr bufPtr : BitVec 64)
    (dqLock : Dfrac) (chunk : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded stdinConsumeAtom pl) :
    AbiCallOk onExit (pl.atomAddr stdinConsumeAtom.id) ctx
      (stdinConsumeFullSpec pl m lockPtr bufPtr dqLock chunk) := by
  let base := stdinInstanceAddr pl
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun _ _ _ => False
  }
  have hLower := stdinConsume_lower_l2 (onExit := onExit) (envCtx := envCtx) hcode
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 2 0
    pre := fun args =>
      ⌜args = [.int .w64 lockPtr, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
      ptsToU64 lockPtr dqLock base ∗
      StdinLockedHdr pl m bufPtr 0 chunk.length ∗
      ptsTo bufPtr .full chunk ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)
    post := fun _ _ =>
      ptsToU64 lockPtr dqLock base ∗
      StdinLockedEmptyAt pl m bufPtr
  }
  refine abiCallOk_of_abiLowerSoundTermNoTpidr_conseq
    (v4Spec := v4Spec) (Nat.le_refl _)
    (fun rb => by
      change (stdinConsumeFullSpec pl m lockPtr bufPtr dqLock chunk).pre rb ⊢
        v4Spec.pre [.int .w64 rb.x0, .int .w64 rb.x1]
      dsimp only [stdinConsumeFullSpec, v4Spec]
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, _⟩ => ?_
      exact pure_sepConj_intro_left (by rw [hx0, hx1]) Entails.rfl)
    (fun _ _ => Entails.rfl)
    hLower
    (fun args ab => by
      change (v4Spec.pre args ∗ emp) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } stdinConsume_l2 ab
          (fun _ => |==> (emp ∗ v4Spec.post args [])) _ _ args
      dsimp only [v4Spec, StdinLockedHdr]
      refine Entails.trans (by sep_cancel :
        ((⌜args = [.int .w64 lockPtr, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
          ptsToU64 lockPtr dqLock base ∗
          (⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
              bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
              bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
              0 ≤ chunk.length ∧ chunk.length ≤ 8192⌝ ∗
           ptsToU32 base .full 1#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
           ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
           ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
           ptsToU64 (base + 24#64) .full 0#64 ∗
           ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 chunk.length) ∗
           ptsToU8 (base + 40#64) .full 0#8 ∗
           ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
           m.Block bufPtr 8192 ∗
           ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
           ptsTo (base + 52#64) .full (List.replicate 4 0#8)) ∗
          ptsTo bufPtr .full chunk ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)) ∗ emp) ⊢
        ⌜args = [.int .w64 lockPtr, .int .w64 (BitVec.ofNat 64 chunk.length)]⌝ ∗
        ⌜base ≠ 0#64 ∧ base.toNat % 8 = 0 ∧ base.toNat + 56 ≤ 2 ^ 48 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + 8192 ≤ USER_VA_LIMIT ∧ bufPtr.toNat + 8192 ≤ 2 ^ 64 ∧
          0 ≤ chunk.length ∧ chunk.length ≤ 8192⌝ ∗
        (ptsToU64 lockPtr dqLock base ∗
         ptsToU64 (base + 24#64) .full 0#64 ∗
         ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 chunk.length) ∗
         (ptsToU32 base .full 1#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
          ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
          ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
          ptsToU8 (base + 40#64) .full 0#8 ∗
          ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
          m.Block bufPtr 8192 ∗
          ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
          ptsTo (base + 52#64) .full (List.replicate 4 0#8) ∗
          ptsTo bufPtr .full chunk ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)))) ?_
      refine pure_sepConj_elim_left fun hargs => pure_sepConj_elim_left
        fun ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64, _, hchunk_le⟩ => ?_
      subst hargs
      exact stdinConsume_wp envCtx { tlsBase := 0#64 } ab _ lockPtr base
        (BitVec.ofNat 64 chunk.length) dqLock _ _ _ (by
          have huninit_merge :
              (ptsToUninit bufPtr chunk.length ∗
                ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)) =
              ptsToUninit bufPtr 8192 := by
            have heq : 8192 = chunk.length + (8192 - chunk.length) := by omega
            conv => rhs; rw [heq]
            exact (ptsToUninit_add (by omega)).symm
          let Rest : SepProp :=
            ptsToU64 lockPtr dqLock base ∗
            ptsToU32 base .full 1#32 ∗ ptsToU8 (base + 4#64) .full 0#8 ∗
            ptsTo (base + 5#64) .full [0#8, 0#8, 0#8] ∗
            ptsToU64 (base + 8#64) .full bufPtr ∗ ptsToU64 (base + 16#64) .full 8192#64 ∗
            ptsToU64 (base + 24#64) .full (BitVec.ofNat 64 chunk.length) ∗
            ptsToU64 (base + 32#64) .full (BitVec.ofNat 64 chunk.length) ∗
            ptsToU8 (base + 40#64) .full 0#8 ∗
            ptsTo (base + 41#64) .full (List.replicate 7 0#8) ∗
            m.Block bufPtr 8192 ∗
            ptsToU32 (base + 48#64) .full Pure.ONCE_COMPLETE ∗
            ptsTo (base + 52#64) .full (List.replicate 4 0#8) ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 chunk.length) (8192 - chunk.length)
          refine Entails.trans (by dsimp only [Rest]; sep_cancel :
            _ ⊢ ptsTo bufPtr .full chunk ∗ Rest) ?_
          refine Entails.trans (sepConj_mono_left Rest (ptsTo_uninit_of_full bufPtr chunk)) ?_
          refine Entails.trans (bupd_frame_r _ Rest) (bupd_mono ?_)
          dsimp only [Rest, StdinLockedEmptyAt, StdinLockedHdr]
          simp only [sepExists_sepConj_right]
          refine Entails.trans ?_ (sepExists_intro _ chunk.length)
          rw [← huninit_merge]
          sep_cancel
          exact ⟨hbase_ne, hbase_al, hbase_bnd, hbuf_ne, hbuf_al, hbuf_va, hbuf_64,
            by omega, hchunk_le⟩))

#derive_fn_specs sym "_RNvXs8_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_9StdinLockNtB7_7BufRead7consume"
  from stdin_consume_full_atom_ok as stdin_consume_full_sym_ok

end VerifiedLibraries.RustStd

end
