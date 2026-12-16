/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartInit
public import VerifiedLibraries.RustStd.Proofs.Rt.LangStartCleanup
public import VerifiedLibraries.RustStd.Proofs.Rt.StackOverflowMake
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Poll
public import VerifiedLibraries.MuslRust.Proofs.Leaves.Sigaction
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Sync.Once
public import VerifiedLibraries.RustStd.Proofs.CcTable
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Generated.RustStdAtoms
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Relax
import VerifiedLibraries.RustStd.Proofs.Builtins.Cas8Acq
import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4WpInit
import VerifiedLibraries.RustStd.Proofs.Rt.LangStartV4WpCleanup

/-!
# Unified ProofLib V4 WP & Environment Assembly for `std::rt::lang_start_internal`

- **Layer / Role**: Untrusted proof assembly (`Role::Proof`, `0` TCB).
- **Purpose**: Builds the placement-generic `Arm64EnvCtx` for all 9 direct callees and 1 indirect
  `main` callback of `langStartInternalAtom`, proves its `FnSpecAt` obligations, composes
  `LangStartV4WpInit` (`BLK 0 → 20`) with `LangStartV4WpCleanup` (`BLK 20 → 31 → 21 → 22`) into
  one polymorphic `wpFnTerm` theorem (`langStart_v4_wpFn`), and exports the ready-to-instantiate
  `AbiCallOk` tie-in (`langStart_abiCallOk_of_v4_lower`) shared by all `LangStart` and
  `LangStartAt` contracts (`init`, `uninit`, `uninit_ready`, arbitrary `VaGranularity`).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd.RtV4

open Arm64
open AsmCore.Process
open AtomSep
open AtomSep.ABI.V2
open AtomSep.ObjLink
open ProofLib.V4
open ProofLib.Arm64.V4
open ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.MuslRust
open VerifiedLibraries.RustStd

/-! ## 1. Pure Helpers -/

private theorem unix_off_mod8 {u : BitVec 64} (hal : u.toNat % 8 = 0)
    (hbnd : u.toNat + 112 ≤ 2 ^ 64) {k : Nat} (hk : k ≤ 104) (hk8 : k % 8 = 0) :
    (u + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hlt : u.toNat + k < 2 ^ 64 := by omega
  have hk' : (BitVec.ofNat 64 k).toNat = k := by simp [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_add, hk', Nat.mod_eq_of_lt hlt]
  omega

private theorem validPpollStdioBuf_stdioUfdsBs :
    ValidPpollStdioBuf 3 stdioUfdsBs := by
  refine ⟨by decide, fun i hi => ?_⟩
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide

private theorem ppollClearRevents_stdioUfdsBs :
    ppollClearRevents stdioUfdsBs = stdioUfdsBs := by
  decide

private theorem updateSigActions_preserves_ne (acts : BitVec 32 → SigAction)
    (s t : BitVec 32) (sa : SigAction) (hne : t ≠ s) :
    updateSigActions acts s sa t = acts t := by
  simp [updateSigActions, hne]

private theorem sigaction_split_152 (a : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length = 152) :
    ptsTo a .full bs ⊢
      |==> (ptsToUninit a 16 ∗ ptsTo (a + 16#64) .full ((bs.drop 16).take 120) ∗
            ptsToUninit (a + 0x88#64) 4 ∗ ptsTo (a + 140#64) .full (bs.drop 140)) := by
  have h1 : bs = bs.take 16 ++ ((bs.drop 16).take 120 ++ ((bs.drop 136).take 4 ++ bs.drop 140)) := by
    have ha := (List.take_append_drop 16 bs).symm
    have hb := (List.take_append_drop 120 (bs.drop 16)).symm
    have hc := (List.take_append_drop 4 (bs.drop 136)).symm
    have hd : (bs.drop 16).drop 120 = bs.drop 136 := by simp [List.drop_drop]
    have he : (bs.drop 136).drop 4 = bs.drop 140 := by simp [List.drop_drop]
    rw [he] at hc; rw [hd, hc] at hb; rw [hb] at ha; exact ha
  have hl1 : (bs.take 16).length = 16 := by simp [hlen]
  have hl2 : ((bs.drop 16).take 120).length = 120 := by simp [hlen]
  have hl3 : ((bs.drop 136).take 4).length = 4 := by simp [hlen]
  have hl4 : (bs.drop 140).length = 12 := by simp [hlen]
  have hp : ptsTo a .full bs =
      (ptsTo a .full (bs.take 16) ∗
       ptsTo (a + 16#64) .full ((bs.drop 16).take 120) ∗
       ptsTo (a + 0x88#64) .full ((bs.drop 136).take 4) ∗
       ptsTo (a + 140#64) .full (bs.drop 140)) := by
    have hA := ptsTo_append (addr := a) (dq := .full)
      (bs1 := bs.take 16) (bs2 := (bs.drop 16).take 120 ++ ((bs.drop 136).take 4 ++ bs.drop 140))
      (by simp [hl1, hl2, hl3, hl4])
    have hB := ptsTo_append (addr := a + 16#64) (dq := .full)
      (bs1 := (bs.drop 16).take 120) (bs2 := (bs.drop 136).take 4 ++ bs.drop 140)
      (by simp [hl2, hl3, hl4])
    have hC := ptsTo_append (addr := a + 0x88#64) (dq := .full)
      (bs1 := (bs.drop 136).take 4) (bs2 := bs.drop 140)
      (by simp [hl3, hl4])
    have h136 : a + 16#64 + BitVec.ofNat 64 ((bs.drop 16).take 120).length = a + 0x88#64 := by
      rw [hl2, BitVec.add_assoc]; rfl
    have h140 : a + 0x88#64 + BitVec.ofNat 64 ((bs.drop 136).take 4).length = a + 140#64 := by
      rw [hl3, BitVec.add_assoc]; rfl
    rw [← h1] at hA
    rw [hA, hl1, hB, h136, hC, h140]
  rw [hp]
  have hu1 : ptsTo a .full (bs.take 16) ⊢ |==> ptsToUninit a 16 := by
    simpa only [hl1] using ptsTo_uninit_of_full a (bs.take 16)
  have hu3 : ptsTo (a + 0x88#64) .full ((bs.drop 136).take 4) ⊢ |==> ptsToUninit (a + 0x88#64) 4 := by
    simpa only [hl3] using ptsTo_uninit_of_full (a + 0x88#64) ((bs.drop 136).take 4)
  refine Entails.trans (sepConj_mono hu1 (sepConj_mono Entails.rfl (sepConj_mono hu3 Entails.rfl))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_frame_r _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_frame_l _ _)) ?_
  exact bupd_sepConj _ _

private theorem readArgs_cc0_1 (rb : MachineRegs) : readCallConvArgs cc0_1 rb = [] := rfl
private theorem readRets_cc0_1 (rb : MachineRegs) : readCallConvRets cc0_1 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc1_1 (rb : MachineRegs) : readCallConvArgs cc1_1 rb = [.int .w64 rb.x0] := rfl
private theorem readRets_cc1_1 (rb : MachineRegs) : readCallConvRets cc1_1 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc2_1 (rb : MachineRegs) : readCallConvArgs cc2_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1] := rfl
private theorem readRets_cc2_1 (rb : MachineRegs) : readCallConvRets cc2_1 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc3_1 (rb : MachineRegs) : readCallConvArgs cc3_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2] := rfl
private theorem readRets_cc3_1 (rb : MachineRegs) : readCallConvRets cc3_1 rb = [.int .w64 rb.x0] := rfl
private theorem readArgs_cc5_0 (rb : MachineRegs) :
    readCallConvArgs cc5_0 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc5_0 (rb : MachineRegs) : readCallConvRets cc5_0 rb = [] := rfl
private theorem readArgs_cc5_1 (rb : MachineRegs) :
    readCallConvArgs cc5_1 rb = [.int .w64 rb.x0, .int .w64 rb.x1, .int .w64 rb.x2, .int .w64 rb.x3, .int .w64 rb.x4] := rfl
private theorem readRets_cc5_1 (rb : MachineRegs) : readCallConvRets cc5_1 rb = [.int .w64 rb.x0] := rfl

private theorem fnSpecAt_of_v4AbiCallOk {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {cc : CallConv Arm64Loc} {stackNeed : Nat}
    {sig : CallSig} {v4Spec : V4CallSpec SepProp}
    (hSig : callConvToCallSig? cc stackNeed .sysv = some sig)
    (hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) .sysv) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig v4Spec) :=
  fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

private theorem reaches_pull_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {P : Prop} {R : SepProp} {post : BitVec 64 → SepProp}
    (h : P → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜P⌝ ∗ R)) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ R)) (by sep_perm) (Reaches.pure_left h)

private theorem reaches_pull_exists {α : Type _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C : SepProp} {F : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ F x) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (∃ₛ x, F x)) post := by
  refine Reaches.mono_pre (P' := (∃ₛ x, F x) ∗ (A ∗ B ∗ C)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  exact Reaches.exists_left fun x => Reaches.mono_pre (by sep_perm) (h x)

private theorem frame_post_pull {P : Prop} {body : MachineRegs → SepProp} {F : SepProp} :
    ((⌜P⌝ ∗ (∃ₛ rb', body rb')) ∗ F) ⊢ (⌜P⌝ ∗ (∃ₛ rb', body rb' ∗ F)) := by
  refine Entails.trans (Q := ⌜P⌝ ∗ ((∃ₛ rb', body rb') ∗ F)) (by sep_perm) ?_
  refine sepConj_mono Entails.rfl ?_
  rw [sepExists_sepConj_left]
  exact Entails.rfl

private theorem elim_exists_nested {α : Type _} {A : SepProp} {F : α → SepProp} {B C D : SepProp}
    (h : ∀ x, (A ∗ F x ∗ B ∗ C) ⊢ D) :
    (A ∗ ((∃ₛ x, F x) ∗ B) ∗ C) ⊢ D := by
  refine Entails.trans (Q := (∃ₛ x, F x) ∗ (A ∗ B ∗ C)) (by sep_perm) ?_
  rw [sepExists_sepConj_left]
  exact sepExists_elim fun x => Entails.trans (by sep_perm) (h x)

/-! ## 2. V4 Callee Specs (`V4CallSpec SepProp`) -/

private def v4CasRelaxSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1, .int .w64 ptr] =>
        ⌜x0 = 0#64 ∧ x1 = 1#64 ∧ ptr.toNat % 8 = 0⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full 0#64
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 _, .int .w64 ptr] =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full 1#64
    | _ => ⌜False⌝

private def v4PollSpec (stdinBytes : List (BitVec 8)) (dq1 dq2 : Dfrac) (e1 e2 : FdEntry) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 ufds, .int .w64 nfds, .int .w64 timeout] =>
        ⌜nfds = 3#64 ∧ timeout = 0#64 ∧ ufds.toNat + 24 ≤ 2 ^ 64 ∧
         (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
         (e2.kind = .stdio ∨ e2.kind = .localFile)⌝ ∗
        ptsTo ufds .full stdioUfdsBs ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 ufds, .int .w64 _, .int .w64 _] =>
        ⌜rets = [.int .w64 0#64]⌝ ∗
        ptsTo ufds .full stdioUfdsBs ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2
    | _ => ⌜False⌝

private def v4SignalSpec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8) :
    V4CallSpec SepProp where
  cc := ccId_gpr 2 1
  pre := fun args =>
    match args with
    | [.int .w64 sig, .int .w64 disp] =>
        ⌜sig = 13#64 ∧ disp = 1#64⌝ ∗
        sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗
        MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 0#64]⌝ ∗
    (∃ₛ acts : BitVec 32 → SigAction,
      ⌜acts LINUX_SIGSEGV = {} ∧ acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
      sigActionsOwn acts) ∗
    sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]

private def v4SysconfSpec (pl : LinkPlacement) (dqLibc : Dfrac) : V4CallSpec SepProp where
  cc := ccId_gpr 1 1
  pre := fun args =>
    match args with
    | [.int .w64 name] =>
        ⌜name = 30#64⌝ ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 4096#64]⌝ ∗ ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64

private def v4SigactionQuerySpec (signum : BitVec 64) (Pacts : (BitVec 32 → SigAction) → Prop)
    (F : SepProp) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 sig, .int .w64 act, .int .w64 old] =>
        ∃ₛ (acts : BitVec 32 → SigAction) (oldBs : List (BitVec 8)),
          ⌜sig = signum ∧ act = 0#64 ∧ old ≠ 0#64 ∧ old.toNat + 152 ≤ 2 ^ 64 ∧
           acts (signum.truncate 32) = {} ∧ Pacts acts ∧ oldBs.length = 152⌝ ∗
          sigActionsOwn acts ∗ ptsTo old .full oldBs ∗ F
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 _, .int .w64 old] =>
        ∃ₛ (mid tail : List (BitVec 8)),
          ⌜rets = [.int .w64 0#64] ∧ mid.length = 128 ∧ tail.length = 12⌝ ∗
          (∃ₛ acts : BitVec 32 → SigAction, ⌜Pacts acts⌝ ∗ sigActionsOwn acts) ∗
          ptsTo old .full (leBytes64 0#64) ∗
          ptsTo (old + 8#64) .full mid ∗
          ptsTo (old + 136#64) .full (leBytes32 0#32) ∗
          ptsTo (old + 140#64) .full tail ∗ F
    | _ => ⌜False⌝

private def v4SigactionSetSpec (pl : LinkPlacement) (dqThr : Dfrac) (thrByte : BitVec 8)
    (signum : BitVec 64) (Ppre Ppost : (BitVec 32 → SigAction) → Prop) :
    V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 sig, .int .w64 act, .int .w64 old] =>
        ∃ₛ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
          ⌜sig = signum ∧ old = 0#64 ∧ act ≠ 0#64 ∧ act.toNat + 152 ≤ 2 ^ 64 ∧
           actBs.length = 152 ∧ Ppre acts⌝ ∗
          sigActionsOwn acts ∗ sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsTo act .full actBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 act, .int .w64 _] =>
        ∃ₛ (acts' : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
          ⌜rets = [.int .w64 0#64] ∧ actBs.length = 152 ∧ Ppost acts'⌝ ∗
          sigActionsOwn acts' ∗ sigMaskOwn 0#64 ∗
          MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsTo act .full actBs
    | _ => ⌜False⌝

private def v4MakeHandlerSpec (vg : VaGranularity) (pl : LinkPlacement) (auxvPtr : BitVec 64)
    (dqLibc dqAuxv : Dfrac) (auxPairs : List (BitVec 64 × BitVec 64)) : V4CallSpec SepProp where
  cc := ccId_gpr 1 1
  pre := fun args =>
    match args with
    | [.int .w64 x0] =>
        ⌜x0 = 1#64 ∧
         (unixGlobalsAddr pl).toNat % 8 = 0 ∧
         (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
         (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
         (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧
         auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
        ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
        ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ base : BitVec 64,
      ⌜rets = [.int .w64 (base + 4096#64)] ∧
       MMAP_MIN_ADDR ≤ base.toNat ∧
       base.toNat % PAGE_SIZE = 0 ∧
       base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
      ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
      ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
      ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗ altStackInstalled base auxPairs

private def v4OnceCallSpec (pl : LinkPlacement) (ab0 base : BitVec 64)
    (dqLse dqCleanupVtab : Dfrac) (lseFlag : BitVec 8)
    (cleanupPre cleanupPost : BitVec 64 → SepProp) (F : SepProp) : V4CallSpec SepProp where
  cc := ccId_gpr 5 0
  pre := fun args =>
    match args with
    | [.int .w64 cAddr, .int .w64 _, .int .w64 clPtr, .int .w64 vtab, .int .w64 _] =>
        ⌜cAddr = cleanupGlobalAddr pl ∧ (cleanupGlobalAddr pl).toNat % 4 = 0 ∧
         clPtr = ab0 ∧ vtab = cleanupVtableAddr pl⌝ ∗
        ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
        ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
        ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
        cleanupPre base ∗ F
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = []⌝ ∗
    ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
    ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
    ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
    ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
    cleanupPost base ∗ F

private def v4ErrnoSpec (tp : BitVec 64) : V4CallSpec SepProp where
  cc := ccId_gpr 0 1
  pre := fun args =>
    match args with
    | [] => tpidrOwn .discarded tp
    | _ => ⌜False⌝
  post := fun _ rets =>
    ⌜rets = [.int .w64 (tp - 0xa4#64)]⌝ ∗ tpidrOwn .discarded tp

private def v4CasAcqSpec (lseAddr : BitVec 64) (dqLse : Dfrac) (lseFlag : BitVec 8)
    (F : SepProp) : V4CallSpec SepProp where
  cc := ccId_gpr 3 1
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 _, .int .w64 ptr] =>
        ⌜x0 = 0#64 ∧ ptr.toNat % 8 = 0⌝ ∗
        ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full 0#64 ∗ F
    | _ => ⌜False⌝
  post := fun args rets =>
    match args with
    | [.int .w64 _, .int .w64 desired, .int .w64 ptr] =>
        ⌜rets = [.int .w64 0#64]⌝ ∗ ptsToU8 lseAddr dqLse lseFlag ∗ ptsToU64 ptr .full desired ∗ F
    | _ => ⌜False⌝

private def v4MainCallbackSpec (mainDataPtr : BitVec 64) (retCode : BitVec 32)
    (mainPre mainPost : SepProp) : V4CallSpec SepProp where
  cc := ccId_gpr 1 1
  pre := fun args =>
    match args with
    | [.int .w64 d] => ⌜d = mainDataPtr⌝ ∗ mainPre
    | _ => ⌜False⌝
  post := fun _ rets =>
    ∃ₛ r : BitVec 64, ⌜rets = [.int .w64 r] ∧ r.truncate 32 = retCode⌝ ∗ mainPost

/-! ## 3. Lifting Each Callee `AbiCallOk` to `FnSpecAt` -/

private theorem fnSpecAt_casRelax {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {dqLse : Dfrac} {lseFlag : BitVec 8}
    (h : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_relax") ctx
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_relax")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv)
        (v4CasRelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc3_1) (stackNeed := 0) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc3_1, readRets_cc3_1, v4CasRelaxSpec]
  refine reaches_pull_pure fun ⟨hx0, hx1, hal⟩ => ?_
  have h1 := h rb cap hsp hcap
  dsimp only [aarch64Cas8RelaxSpec] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · refine Entails.trans (pure_sepConj_intro_left hal Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun ⟨hr0, _⟩ => ?_
    simp only [hx0, hx1, beq_self_eq_true, ↓reduceIte]
    exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl

private theorem fnSpecAt_poll {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {stdinBytes : List (BitVec 8)} {dq1 dq2 : Dfrac} {e1 e2 : FdEntry}
    (h : AbiCallOk onExit (pl.symAddr "poll") ctx (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "poll")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 64 .sysv) (v4PollSpec stdinBytes dq1 dq2 e1 e2)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc3_1) (stackNeed := 64) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc3_1, readRets_cc3_1, v4PollSpec]
  refine reaches_pull_pure fun ⟨hx1, hx2, hnw, he1, he2⟩ => ?_
  have h1 := h rb cap hsp hcap
  dsimp only [pollStdioSpec] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · have hp : 0 < (rb.x1.truncate 32).toNat ∧ (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds ∧
        rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64 ∧
        ValidPpollStdioBuf (rb.x1.truncate 32).toNat stdioUfdsBs ∧
        rb.x2.truncate 32 = 0#32 ∧
        (e1.kind = .stdio ∨ e1.kind = .localFile) ∧
        (e2.kind = .stdio ∨ e2.kind = .localFile) := by
      rw [hx1, hx2]
      exact ⟨by decide, by decide, hnw, validPpollStdioBuf_stdioUfdsBs, rfl, he1, he2⟩
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun hr0 => ?_
    rw [ppollClearRevents_stdioUfdsBs]
    exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl

private theorem fnSpecAt_signal {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {dqThr : Dfrac} {thrByte : BitVec 8}
    (h : AbiCallOk onExit (pl.symAddr "signal") ctx (signalSpec pl dqThr thrByte (fun _ => {}))) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "signal")
      (V4CallSpec.toCallSpec (CallSig.c 2 1 544 .sysv) (v4SignalSpec pl dqThr thrByte)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc2_1) (stackNeed := 544) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc2_1, readRets_cc2_1, v4SignalSpec]
  refine reaches_pull_pure fun ⟨hx0, hx1⟩ => ?_
  have h1 := h rb cap hsp hcap
  dsimp only [signalSpec] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · have hp : ValidMuslSignum (rb.x0.truncate 32) ∧
        (rb.x1 = SIG_DFL ∨ rb.x1 = SIG_IGN ∨
         rb.x0.truncate 32 = LINUX_SIGSEGV ∨ rb.x0.truncate 32 = LINUX_SIGBUS) := by
      rw [hx0, hx1]
      exact ⟨⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩, Or.inr (Or.inl rfl)⟩
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun hr0 => ?_
    rw [hx0]
    refine Entails.trans
      (Q := (∃ₛ newSa : SigAction,
        sigActionsOwn (updateSigActions (fun _ => {}) (BitVec.truncate 32 13#64) newSa)) ∗
        (sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]))
      (by sep_perm) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun newSa => ?_
    have h11 : updateSigActions (fun _ => {}) (BitVec.truncate 32 13#64) newSa LINUX_SIGSEGV = {} :=
      updateSigActions_preserves_ne _ _ _ _ (by decide)
    have h7 : updateSigActions (fun _ => {}) (BitVec.truncate 32 13#64) newSa LINUX_SIGBUS = {} :=
      updateSigActions_preserves_ne _ _ _ _ (by decide)
    have h6 : updateSigActions (fun _ => {}) (BitVec.truncate 32 13#64) newSa LINUX_SIGABRT = {} :=
      updateSigActions_preserves_ne _ _ _ _ (by decide)
    refine pure_sepConj_intro_left (by simp [hr0]) ?_
    refine sepConj_mono ?_ Entails.rfl
    exact Entails.trans (pure_sepConj_intro_left ⟨h11, h7, h6⟩ Entails.rfl)
      (sepExists_intro (fun acts =>
        ⌜acts LINUX_SIGSEGV = {} ∧ acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
        sigActionsOwn acts) (updateSigActions (fun _ => {}) (BitVec.truncate 32 13#64) newSa))

private theorem fnSpecAt_sysconf {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {dqLibc : Dfrac}
    (h : AbiCallOk onExit (pl.symAddr "sysconf") ctx (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "sysconf")
      (V4CallSpec.toCallSpec (CallSig.c 1 1 400 .sysv) (v4SysconfSpec pl dqLibc)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc1_1) (stackNeed := 400) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc1_1, readRets_cc1_1, v4SysconfSpec]
  refine reaches_pull_pure fun hx0 => ?_
  have h1 := h rb cap hsp hcap
  dsimp only [sysconfPagesizeSpec] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · have hp : rb.x0.truncate 32 = 30#32 := by rw [hx0]; rfl
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun hr0 => ?_
    exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl

private theorem fnSpecAt_sigactionQuery {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {signum : BitVec 64} {Pacts : (BitVec 32 → SigAction) → Prop} {F : SepProp}
    (hValid : ValidMuslSignum (signum.truncate 32))
    (h : ∀ acts : BitVec 32 → SigAction,
      AbiCallOk onExit (pl.symAddr "sigaction") ctx (sigactionQueryOldOwnUninitSpec acts)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "sigaction")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 224 .sysv) (v4SigactionQuerySpec signum Pacts F)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc3_1) (stackNeed := 224) rfl ?_
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc3_1, readRets_cc3_1, v4SigactionQuerySpec]
  refine reaches_pull_exists fun acts => reaches_pull_exists fun oldBs =>
    reaches_pull_pure fun ⟨hx0, hx1, hx2ne, hx2nw, hAct0, hPacts, hLen⟩ => ?_
  refine Reaches.bupd_left
    (Entails.trans (Q := ptsTo rb.x2 .full oldBs ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ sigActionsOwn acts ∗ F))
      (by sep_perm)
      (Entails.trans (sepConj_mono (sigaction_split_152 rb.x2 oldBs hLen) Entails.rfl) (bupd_frame_r _ _))) ?_
  have h1 := (AbiCallOk.def_iff.mp (h acts)) rb cap hsp hcap
  dsimp only [sigactionQueryOldOwnUninitSpec, libcSigactionQueryOldOwnUninitSpec] at h1
  have hFrame := Reaches.frame (R := ptsTo (rb.x2 + 16#64) .full ((oldBs.drop 16).take 120) ∗
      ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140) ∗ F) h1
  refine Reaches.conseq ?_ (fun pc' => ?_) hFrame
  · have hp : ValidMuslSignum (rb.x0.truncate 32) ∧ rb.x1 = 0#64 ∧
        rb.x2 ≠ 0#64 ∧ rb.x2.toNat + 152 ≤ 2 ^ 64 := ⟨by rw [hx0]; exact hValid, hx1, hx2ne, hx2nw⟩
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine Entails.trans frame_post_pull (sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_))
    refine Entails.trans
      (Q := ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (⌜rb'.x0 = 0#64⌝ ∗ sigActionsOwn acts ∗
         ptsTo rb.x2 .full (leBytes64 (acts (rb.x0.truncate 32)).handler ++ leBytes64 (acts (rb.x0.truncate 32)).mask) ∗
         ptsTo (rb.x2 + 0x88#64) .full (leBytes32 ((acts (rb.x0.truncate 32)).flags.truncate 32)) ∗
         ptsTo (rb.x2 + 16#64) .full ((oldBs.drop 16).take 120) ∗
         ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140) ∗ F)) (by sep_perm) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun hr0 => ?_
    rw [hx0, hAct0]
    have hDfl : (({} : SigAction).handler = 0#64) ∧ (({} : SigAction).mask = 0#64) ∧
        (({} : SigAction).flags = 0#64) := ⟨rfl, rfl, rfl⟩
    rw [hDfl.1, hDfl.2.1, hDfl.2.2]
    have hl120 : ((oldBs.drop 16).take 120).length = 120 := by simp [hLen]
    have hl12 : (oldBs.drop 140).length = 12 := by simp [hLen]
    have hSpl16 := ptsTo_append (addr := rb.x2) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := leBytes64 0#64) (by decide)
    have hMrg128 := (ptsTo_append (addr := rb.x2 + 8#64) (dq := .full)
      (bs1 := leBytes64 0#64) (bs2 := (oldBs.drop 16).take 120)
      (by rw [show (leBytes64 0#64).length = 8 from rfl, hl120]; omega)).symm
    have hAdd16 : rb.x2 + 8#64 + BitVec.ofNat 64 (leBytes64 0#64).length = rb.x2 + 16#64 := by
      rw [show (leBytes64 0#64).length = 8 from rfl, BitVec.add_assoc]; rfl
    rw [hAdd16] at hMrg128
    have hOff136 : rb.x2 + 0x88#64 = rb.x2 + 136#64 := rfl
    rw [hSpl16, show (leBytes64 0#64).length = 8 from rfl, hOff136]
    refine Entails.trans ?_ (sepExists_intro _ (leBytes64 0#64 ++ (oldBs.drop 16).take 120))
    refine Entails.trans ?_ (sepExists_intro _ (oldBs.drop 140))
    refine pure_sepConj_intro_left ⟨by simp [hr0], by simp [leBytes64, hl120], hl12⟩ ?_
    refine Entails.trans
      (Q := sigActionsOwn acts ∗
        (ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64) ∗
         ptsTo (rb.x2 + 16#64) .full ((oldBs.drop 16).take 120)) ∗
        ptsTo rb.x2 .full (leBytes64 0#64) ∗
        ptsTo (rb.x2 + 136#64) .full (leBytes32 (BitVec.truncate 32 0#64)) ∗
        ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140) ∗ F) (by sep_perm) ?_
    rw [hMrg128]
    refine Entails.trans (sepConj_mono
      (Entails.trans (pure_sepConj_intro_left hPacts Entails.rfl)
        (sepExists_intro (fun a => ⌜Pacts a⌝ ∗ sigActionsOwn a) acts))
      Entails.rfl) ?_
    change _ ⊢ (∃ₛ acts, ⌜Pacts acts⌝ ∗ sigActionsOwn acts) ∗
      ptsTo rb.x2 .full (leBytes64 0#64) ∗
      ptsTo (rb.x2 + 8#64) .full (leBytes64 0#64 ++ (oldBs.drop 16).take 120) ∗
      ptsTo (rb.x2 + 136#64) .full (leBytes32 0#32) ∗
      ptsTo (rb.x2 + 140#64) .full (oldBs.drop 140) ∗ F
    sep_perm

private theorem fnSpecAt_sigactionSet {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {dqThr : Dfrac} {thrByte : BitVec 8}
    {signum : BitVec 64} {Ppre Ppost : (BitVec 32 → SigAction) → Prop}
    (hValid : ValidMuslSignum (signum.truncate 32))
    (hSig : signum.truncate 32 = LINUX_SIGSEGV ∨ signum.truncate 32 = LINUX_SIGBUS)
    (hStep : ∀ acts sa, Ppre acts → Ppost (updateSigActions acts (signum.truncate 32) sa))
    (h : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "sigaction") ctx (sigactionSetNullSpec pl dqThr .full thrByte acts actBs)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "sigaction")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 224 .sysv)
        (v4SigactionSetSpec pl dqThr thrByte signum Ppre Ppost)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc3_1) (stackNeed := 224) rfl ?_
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc3_1, readRets_cc3_1, v4SigactionSetSpec]
  refine reaches_pull_exists fun acts => reaches_pull_exists fun actBs =>
    reaches_pull_pure fun ⟨hx0, hx2, hx1ne, hx1nw, hLen, hPpre⟩ => ?_
  have h1 := (AbiCallOk.def_iff.mp (h acts actBs)) rb cap hsp hcap
  dsimp only [sigactionSetNullSpec, libcSigactionSetNullSpec] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · have hVal : ValidMuslSigactionSet (rb.x0.truncate 32) actBs := by
      rw [hx0]; exact ⟨hLen, hValid, Or.inr (Or.inr hSig)⟩
    have hp : rb.x1 ≠ 0#64 ∧ rb.x1.toNat + 152 ≤ 2 ^ 64 ∧ rb.x2 = 0#64 ∧
        ValidMuslSigactionSet (rb.x0.truncate 32) actBs := ⟨hx1ne, hx1nw, hx2, hVal⟩
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun hr0 => ?_
    refine Entails.trans
      (Q := (∃ₛ newSa : SigAction, sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) newSa)) ∗
        (sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
         ptsTo rb.x1 .full actBs)) (by sep_perm) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun newSa => ?_
    rw [hx0]
    have hPpost := hStep acts newSa hPpre
    refine Entails.trans ?_ (sepExists_intro _ (updateSigActions acts (signum.truncate 32) newSa))
    refine Entails.trans ?_ (sepExists_intro _ actBs)
    refine pure_sepConj_intro_left ⟨by simp [hr0], hLen, hPpost⟩ ?_
    sep_perm

private theorem fnSpecAt_makeHandler {vg : VaGranularity} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    {auxvPtr : BitVec 64} {dqLibc dqAuxv : Dfrac} {auxPairs : List (BitVec 64 × BitVec 64)}
    (h : AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id) ctx
      (makeHandlerMainSpecAt vg pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs)) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr makeHandlerAtom.id)
      (V4CallSpec.toCallSpec (CallSig.c 1 1 208 .sysv)
        (v4MakeHandlerSpec vg pl auxvPtr dqLibc dqAuxv auxPairs)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc1_1) (stackNeed := 208) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc1_1, readRets_cc1_1, v4MakeHandlerSpec]
  refine reaches_pull_pure fun ⟨hx0, huAl, huBnd, hAux, hNe, hAuxNw⟩ => ?_
  have h1 := h rb cap hsp hcap
  dsimp only [makeHandlerMainSpecAt] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · have hp : rb.x0.truncate 32 = 1#32 ∧
        (unixGlobalsAddr pl).toNat % 8 = 0 ∧ (unixGlobalsAddr pl).toNat + 96 ≤ 2 ^ 64 ∧
        (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
        (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64 :=
      ⟨by rw [hx0]; rfl, huAl, huBnd, hAux, hNe, hAuxNw⟩
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine sepExists_mono fun base => ?_
    refine pure_sepConj_elim_left fun ⟨hr0, _, hMin, hPg, hLim⟩ => ?_
    refine pure_sepConj_intro_left ⟨by simp [hr0], hMin, hPg, hLim⟩ ?_
    dsimp only [altStackInstalled]
    sep_perm

private theorem fnSpecAt_onceCall {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {ab0 base : BitVec 64}
    {dqLse dqCleanupVtab : Dfrac} {lseFlag : BitVec 8} {cleanupBodyStack : Nat}
    {cleanupPre cleanupPost : BitVec 64 → SepProp} {F : SepProp}
    (h : AbiCallOk onExit (pl.symAddr onceCallSym) ctx
      (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
        (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
        (dfracHalf dqLse) dqCleanupVtab lseFlag cleanupBodyStack
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPre base)
        (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPost base))) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr onceCallSym)
      (V4CallSpec.toCallSpec (CallSig.c 5 0 (96 + cleanupBodyStack) .sysv)
        (v4OnceCallSpec pl ab0 base dqLse dqCleanupVtab lseFlag cleanupPre cleanupPost F)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc5_0) (stackNeed := 96 + cleanupBodyStack) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc5_0, readRets_cc5_0, v4OnceCallSpec]
  refine reaches_pull_pure fun ⟨hx0, hclAl, hx2, hx3⟩ => ?_
  have h1 := Reaches.frame (R := F) (h rb cap hsp hcap)
  dsimp only [onceCallIncompleteSpec, Pure.ONCE_INCOMPLETE, Pure.ONCE_COMPLETE] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · have hp : rb.x0 = cleanupGlobalAddr pl ∧ (cleanupGlobalAddr pl).toNat % 4 = 0 ∧
        rb.x2 = ab0 ∧ rb.x3 = cleanupVtableAddr pl := ⟨hx0, hclAl, hx2, hx3⟩
    rw [ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
  · refine Entails.trans frame_post_pull (sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_))
    refine Entails.trans
      (Q := ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
         ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
         ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗
         cleanupPost base ∗ F)) (by sep_perm) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    rw [ptsToU8_dfracHalf_eq (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag]
    refine pure_sepConj_intro_left trivial ?_
    sep_perm

private theorem fnSpecAt_errno {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {tp : BitVec 64}
    (h : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__errno_location")
      (V4CallSpec.toCallSpec (CallSig.c 0 1 0 .sysv) (v4ErrnoSpec tp)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc0_1) (stackNeed := 0) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc0_1, readRets_cc0_1, v4ErrnoSpec]
  have h1 := h rb cap hsp hcap
  dsimp only [errnoLocationSpec] at h1
  refine Reaches.conseq Entails.rfl (fun pc' => ?_) h1
  refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  refine Entails.trans (Q := ⌜rb'.x0 = tp - 0xa4#64⌝ ∗ tpidrOwn .discarded tp) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hr0 => ?_
  exact pure_sepConj_intro_left (by simp [hr0]) Entails.rfl

private theorem fnSpecAt_casAcq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {dqLse : Dfrac} {lseFlag : BitVec 8} {F : SepProp}
    (h : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") ctx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64)) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "__aarch64_cas8_acq")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv)
        (v4CasAcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag F)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc3_1) (stackNeed := 0) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc3_1, readRets_cc3_1, v4CasAcqSpec]
  refine reaches_pull_pure fun ⟨hx0, hal⟩ => ?_
  have h1 := Reaches.frame (R := F) (h rb cap hsp hcap)
  dsimp only [aarch64Cas8AcqSpec] at h1
  refine Reaches.conseq ?_ (fun pc' => ?_) h1
  · refine Entails.trans (pure_sepConj_intro_left hal Entails.rfl) (by sep_perm)
  · refine Entails.trans frame_post_pull (sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_))
    refine Entails.trans
      (Q := ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
        (⌜rb'.x0 = 0#64 ∧ OutlineAtomicPreserved rb rb'⌝ ∗
         ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
         ptsToU64 rb.x2 .full (if 0#64 == rb.x0 then rb.x1 else 0#64) ∗ F)) (by sep_perm) ?_
    refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
    refine pure_sepConj_elim_left fun ⟨hr0, _⟩ => ?_
    simp only [hx0, beq_self_eq_true, ↓reduceIte]
    exact pure_sepConj_intro_left (by simp [hr0]) (by sep_perm)

private theorem fnSpecAt_mainCallback {onExit : ProcessOutcome → Prop}
    {mainFnAddr mainDataPtr : BitVec 64} {retCode : BitVec 32} {mainStack : Nat}
    {ctx mainPre mainPost : SepProp} [SepPersistent ctx]
    (h : AbiCallOk onExit mainFnAddr ctx
      { stackNeed := mainStack
        pre := fun rb => ⌜rb.x0 = mainDataPtr⌝ ∗ mainPre
        post := fun _ rb' => ⌜rb'.x0.truncate 32 = retCode⌝ ∗ mainPost }) :
    ctx ⊢ FnSpecAt onExit mainFnAddr
      (V4CallSpec.toCallSpec (CallSig.c 1 1 mainStack .sysv)
        (v4MainCallbackSpec mainDataPtr retCode mainPre mainPost)) := by
  refine fnSpecAt_of_v4AbiCallOk (cc := cc1_1) (stackNeed := mainStack) rfl ?_
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  dsimp only [V4CallSpec.toAbiSpec]; simp only [readArgs_cc1_1, readRets_cc1_1, v4MainCallbackSpec]
  have h1 := h rb cap hsp hcap
  dsimp only at h1
  refine Reaches.conseq Entails.rfl (fun pc' => ?_) h1
  refine sepConj_mono Entails.rfl (sepExists_mono fun rb' => ?_)
  refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_))
  refine pure_sepConj_elim_left fun htr => ?_
  refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
  exact pure_sepConj_intro_left ⟨rfl, htr⟩ Entails.rfl

/-! ## 4. Unified `langStartEnvCtx` & `langStart_v4_wpFn` -/

public section

/-- Symbol-address resolver matching `langStart_hints` (`sym 10..15`). -/
@[expose] def langStartSymAddr (pl : LinkPlacement) : SymId → BitVec 64
  | 10 => currentThreadIdTlsOff pl
  | 11 => unixGlobalsAddr pl
  | 12 => pl.atomAddr signalHandlerAtomId
  | 13 => cleanupGlobalAddr pl
  | 14 => cleanupVtableAddr pl
  | 15 => pl.atomAddr cleanupPanicLocAtomId
  | _  => 0#64

/-- Unified V4 `Arm64EnvCtx` for `lang_start_internal` across arbitrary `vg`, `mainPre`/`mainPost`,
    and `cleanupPre`/`cleanupPost`. -/
def langStartEnvCtx (vg : VaGranularity) (pl : LinkPlacement)
    (tp auxvPtr mainDataPtr mainFnAddr : BitVec 64) (retCode : BitVec 32)
    (dqLse dqThr dqLibc dqAuxv dqCleanupVtab dq1 dq2 : Dfrac)
    (lseFlag thrByte : BitVec 8) (auxPairs : List (BitVec 64 × BitVec 64))
    (stdinBytes : List (BitVec 8)) (e1 e2 : FdEntry)
    (mainPre mainPost : SepProp) (cleanupPre cleanupPost : BitVec 64 → SepProp) : Arm64EnvCtx where
  symAddr := langStartSymAddr pl
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 16 ∧ spec = v4CasRelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag) ∨
    (sym = 1 ∧ cc = 16 ∧ spec = v4PollSpec stdinBytes dq1 dq2 e1 e2) ∨
    (sym = 2 ∧ cc = 11 ∧ spec = v4SignalSpec pl dqThr thrByte) ∨
    (sym = 3 ∧ cc = 6  ∧ spec = v4SysconfSpec pl dqLibc) ∨
    (sym = 4 ∧ cc = 16 ∧
      ((∃ F : SepProp, spec = v4SigactionQuerySpec 11#64 (fun a => a LINUX_SIGSEGV = {} ∧ a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {}) F) ∨
       spec = v4SigactionSetSpec pl dqThr thrByte 11#64
         (fun a => a LINUX_SIGSEGV = {} ∧ a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {})
         (fun a => a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {}) ∨
       (∃ F : SepProp, spec = v4SigactionQuerySpec 7#64 (fun a => a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {}) F) ∨
       spec = v4SigactionSetSpec pl dqThr thrByte 7#64
         (fun a => a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {})
         (fun a => a LINUX_SIGABRT = {}))) ∨
    (sym = 5 ∧ cc = 6  ∧ spec = v4MakeHandlerSpec vg pl auxvPtr dqLibc dqAuxv auxPairs) ∨
    (sym = 6 ∧ cc = 25 ∧ ∃ (ab0 base : BitVec 64) (F : SepProp),
      ab0.toNat % 8 = 0 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT ∧
      spec = v4OnceCallSpec pl ab0 base dqLse dqCleanupVtab lseFlag cleanupPre cleanupPost F) ∨
    (sym = 7 ∧ cc = 1  ∧ spec = v4ErrnoSpec tp) ∨
    (sym = 8 ∧ cc = 16 ∧ ∃ F : SepProp,
      spec = v4CasAcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag F)
  callsInd := fun fnPtr cc spec =>
    fnPtr = mainFnAddr ∧ cc = 6 ∧ spec = v4MainCallbackSpec mainDataPtr retCode mainPre mainPost

/-- Discharges all 9 direct callee `FnSpecAt` obligations of `langStart_lower_l2` for
    `langStartEnvCtx`. -/
theorem langStart_envCtx_calls_ok
    {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {tp auxvPtr mainDataPtr mainFnAddr : BitVec 64} {retCode : BitVec 32}
    {dqLse dqThr dqLibc dqAuxv dqCleanupVtab dq1 dq2 : Dfrac}
    {lseFlag thrByte : BitVec 8} {auxPairs : List (BitVec 64 × BitVec 64)}
    {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    {mainStack cleanupBodyStack : Nat}
    {mainPre mainPost : SepProp} {cleanupPre cleanupPost : BitVec 64 → SepProp}
    (hCasRelax : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_relax") ctx
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hPoll : AbiCallOk onExit (pl.symAddr "poll") ctx
      (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2))
    (hSignal : AbiCallOk onExit (pl.symAddr "signal") ctx
      (signalSpec pl dqThr thrByte (fun _ => {})))
    (hSysconf : AbiCallOk onExit (pl.symAddr "sysconf") ctx
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc))
    (hSaQuery : ∀ acts : BitVec 32 → SigAction,
      AbiCallOk onExit (pl.symAddr "sigaction") ctx (sigactionQueryOldOwnUninitSpec acts))
    (hSaSet : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "sigaction") ctx
        (sigactionSetNullSpec pl dqThr .full thrByte acts actBs))
    (hMake : AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id) ctx
      (makeHandlerMainSpecAt vg pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs))
    (hOnce : ∀ (ab0 base : BitVec 64),
      ab0.toNat % 8 = 0 → MMAP_MIN_ADDR ≤ base.toNat → base.toNat % PAGE_SIZE = 0 →
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT →
      AbiCallOk onExit (pl.symAddr onceCallSym) ctx
        (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
          (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
          (dfracHalf dqLse) dqCleanupVtab lseFlag cleanupBodyStack
          (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPre base)
          (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPost base)))
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hCasAcq : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") ctx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64)) :
    let envCtx := langStartEnvCtx vg pl tp auxvPtr mainDataPtr mainFnAddr retCode
      dqLse dqThr dqLibc dqAuxv dqCleanupVtab dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
      mainPre mainPost cleanupPre cleanupPost
    (∀ (desc : Arm64AtomCalleeDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (spec : V4CallSpec SepProp),
      desc ∈ langStart_hints.callees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc (match desc.sym with | 6 => 96 + cleanupBodyStack | _ => desc.stackNeed)
        desc.flavor = some sig →
      envCtx.calls desc.sym desc.ccId spec →
      pl.isUndefWeakTarget desc.target = false ∧
      (ctx ⊢ FnSpecAt onExit (pl.resolveTarget desc.target desc.addend)
        (V4CallSpec.toCallSpec sig spec))) ∧
    (∀ (desc : Arm64IndCallDesc) (calleeCc : CallConv Arm64Loc)
        (sig : CallSig) (fnPtr : BitVec 64) (spec : V4CallSpec SepProp),
      desc ∈ langStart_hints.indCallees →
      rustStdCallConvTable.lookup desc.ccId = some calleeCc →
      callConvToCallSig? calleeCc mainStack desc.flavor = some sig →
      envCtx.callsInd fnPtr desc.ccId spec →
      (AbiCallOk onExit mainFnAddr ctx
        { stackNeed := mainStack
          pre := fun rb => ⌜rb.x0 = mainDataPtr⌝ ∗ mainPre
          post := fun _ rb' => ⌜rb'.x0.truncate 32 = retCode⌝ ∗ mainPost }) →
      ctx ⊢ FnSpecAt onExit fnPtr (V4CallSpec.toCallSpec sig spec)) := by
  intro envCtx
  refine ⟨?_, ?_⟩
  · intro desc calleeCc sig spec hMem hCc hSig hCall
    simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · -- sym 0: __aarch64_cas8_relax
      rw [show rustStdCallConvTable.lookup 16 = some cc3_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc3_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with ⟨_, _, rfl⟩ | h | h | h | h | h | h | h | h <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_casRelax hCasRelax
    · -- sym 1: poll
      rw [show rustStdCallConvTable.lookup 16 = some cc3_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc3_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | ⟨_, _, rfl⟩ | h | h | h | h | h | h | h <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_poll hPoll
    · -- sym 2: signal
      rw [show rustStdCallConvTable.lookup 11 = some cc2_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc2_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | h | ⟨_, _, rfl⟩ | h | h | h | h | h | h <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_signal hSignal
    · -- sym 3: sysconf
      rw [show rustStdCallConvTable.lookup 6 = some cc1_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc1_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | h | h | ⟨_, _, rfl⟩ | h | h | h | h | h <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_sysconf hSysconf
    · -- sym 4: sigaction (4 modes)
      rw [show rustStdCallConvTable.lookup 16 = some cc3_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc3_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | h | h | h | ⟨_, _, hSa⟩ | h | h | h | h <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      rcases hSa with ⟨F, rfl⟩ | rfl | ⟨F, rfl⟩ | rfl
      · exact fnSpecAt_sigactionQuery (signum := 11#64)
          ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩ hSaQuery
      · exact fnSpecAt_sigactionSet (signum := 11#64)
          ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩
          (Or.inl rfl)
          (fun acts sa ⟨_, h7, h6⟩ =>
            ⟨(updateSigActions_preserves_ne acts _ _ sa (by decide)).trans h7,
             (updateSigActions_preserves_ne acts _ _ sa (by decide)).trans h6⟩) hSaSet
      · exact fnSpecAt_sigactionQuery (signum := 7#64)
          ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩ hSaQuery
      · exact fnSpecAt_sigactionSet (signum := 7#64)
          ⟨by decide, by decide, by decide, by decide, by decide, Or.inl (by decide)⟩
          (Or.inr rfl)
          (fun acts sa ⟨_, h6⟩ =>
            (updateSigActions_preserves_ne acts _ _ sa (by decide)).trans h6) hSaSet
    · -- sym 5: make_handler
      rw [show rustStdCallConvTable.lookup 6 = some cc1_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc1_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | h | h | h | h | ⟨_, _, rfl⟩ | h | h | h <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      have hTgt : pl.resolveTarget (TargetRef.atom { unit := "std", idx := 62 } 0) 0 =
          pl.atomAddr makeHandlerAtom.id := by
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]
        rfl
      rw [hTgt]
      exact fnSpecAt_makeHandler hMake
    · -- sym 6: Once::call
      rw [show rustStdCallConvTable.lookup 25 = some cc5_0 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc5_0, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | h | h | h | h | h | ⟨_, _, ab0, base, F, hab0, hmin, hpg, hlim, rfl⟩ | h | h <;>
        try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero, onceCallSym] using
        fnSpecAt_onceCall (F := F) (hOnce ab0 base hab0 hmin hpg hlim)
    · -- sym 7: __errno_location
      rw [show rustStdCallConvTable.lookup 1 = some cc0_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc0_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | h | h | h | h | h | h | ⟨_, _, rfl⟩ | h <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_errno hErrno
    · -- sym 8: __aarch64_cas8_acq
      rw [show rustStdCallConvTable.lookup 16 = some cc3_1 from rfl, Option.some.injEq] at hCc; subst hCc
      simp only [callConvToCallSig?_cc3_1, Option.some.injEq] at hSig; subst hSig
      simp only [envCtx, langStartEnvCtx] at hCall
      rcases hCall with h | h | h | h | h | h | h | h | ⟨_, _, F, rfl⟩ <;> try (rcases h with ⟨h0, _⟩; cases h0)
      refine ⟨rfl, ?_⟩
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using
        fnSpecAt_casAcq (F := F) hCasAcq
  · intro desc calleeCc sig fnPtr spec hMem hCc hSig hCall hMain
    simp only [langStart_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    subst hMem
    rw [show rustStdCallConvTable.lookup 6 = some cc1_1 from rfl, Option.some.injEq] at hCc; subst hCc
    simp only [callConvToCallSig?_cc1_1, Option.some.injEq] at hSig; subst hSig
    rcases hCall with ⟨rfl, _, rfl⟩
    exact fnSpecAt_mainCallback hMain

/-- Complete polymorphic V4 `wpFnTerm` proof for `langStart_l2` parameterized by `(hAb0Al, hAb0Ne)`
    (covering both `LangStart` and `LangStartAt`, all `VaGranularity` values, and all cleanup
    variants `init`, `uninit`, `uninit_ready`). -/
theorem langStart_v4_wpFn
    {vg : VaGranularity} {pl : LinkPlacement}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal sigpipeVal : BitVec 64}
    {retCode : BitVec 32}
    {dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dq1 dq2 : Dfrac}
    {lseFlag thrByte : BitVec 8} {auxPairs : List (BitVec 64 × BitVec 64)}
    {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    {mainPre mainPost mainFrame postMainFrame P_main finalRest : SepProp}
    {cleanupPre cleanupPost : BitVec 64 → SepProp}
    {post tailPost : List Val → SepProp}
    {ab : AllocaId → BitVec 64}
    (hSigpipe0 : sigpipeVal.truncate 32 = 0#32)
    (hUnixAl : (unixGlobalsAddr pl).toNat % 8 = 0)
    (hUnixBnd : (unixGlobalsAddr pl).toNat + 112 ≤ 2 ^ 64)
    (hCleanupAl : (cleanupGlobalAddr pl).toNat % 4 = 0)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (hAux : (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg)
    (hAuxNe : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (hAuxNw : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hAb0Al : (ab 0).toNat % 16 = 0)
    (hAb0Ne : ab 0 ≠ 0#64)
    (hEntryToMain :
      (ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
       ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
       tpidrOwn .discarded tp ∗
       ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
       ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
       ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
       ErrnoOwn ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ P_main) ⊢
      mainPre ∗ mainFrame)
    (hMainToCleanup : ∀ base : BitVec 64,
      (mainPost ∗ mainFrame ∗
       ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
       ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
       ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
       ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
       altStackInstalled base auxPairs) ⊢
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
      ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      cleanupPre base ∗ postMainFrame)
    (hPost : ∀ base : BitVec 64,
      MMAP_MIN_ADDR ≤ base.toNat → base.toNat % PAGE_SIZE = 0 →
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT →
      (tpidrOwn .discarded tp ∗
       ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
       ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
       ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
       ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
       ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
       ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
       ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
       ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
       ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
       ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
       MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
       sigMaskOwn 0#64 ∗ langStartSigActionsPost ∗
       cleanupPost base ∗ postMainFrame ∗ finalRest) ⊢
      post [.int .w64 (retCode.signExtend 64)]) :
    let envCtx := langStartEnvCtx vg pl tp auxvPtr mainDataPtr mainFnAddr retCode
      dqLse dqThr dqLibc dqAuxv dqCleanupVtab dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
      mainPre mainPost cleanupPre cleanupPost
    (tpidrOwn .discarded tp ∗
     ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
     ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
     MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
     ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
     ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
     ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
     ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
     ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗
     ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
     ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗
     ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
     ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗
     ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
     ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗
     ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
     ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
     ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
     stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
     ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
     physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2 ∗ P_main ∗ finalRest ∗
     allocaRes langStart_l2.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } langStart_l2 ab
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ post rets))
        (fun rets => |==> (allocaRes langStart_l2.allocas ab ∗ tailPost rets))
        onExit
        [.int .w64 mainDataPtr, .int .w64 vtablePtr, .int .w64 argcVal,
         .int .w64 argvVal, .int .w64 sigpipeVal] := by
  intro envCtx
  change _ ⊢ wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } langStart_l2 ab _ _ onExit 0 _
  have hAlloca : allocaRes langStart_l2.allocas ab =
      (⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 160 ∗ emp) := by
    change allocaRes [{ size := 160, align := 16 }] ab = _
    exact allocaRes_singleton _ _
  rw [hAlloca]
  refine Entails.trans (Q := ⌜(ab 0).toNat + 160 ≤ 2 ^ 64⌝ ∗ _) (by sep_perm) ?_
  refine pure_sepConj_elim_left fun hAbNw => ?_
  have hAb0Al8 : (ab 0).toNat % 8 = 0 := by omega
  have hU96Al : (unixGlobalsAddr pl + 96#64).toNat % 8 = 0 :=
    unix_off_mod8 hUnixAl hUnixBnd (k := 96) (by omega) (by decide)
  have hU104Al : (unixGlobalsAddr pl + 104#64).toNat % 8 = 0 :=
    unix_off_mod8 hUnixAl hUnixBnd (k := 104) (by omega) (by decide)
  have hTpidrDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup _)
  refine Entails.trans (Q := tpidrOwn .discarded tp ∗ _) (by sep_perm) ?_
  refine Entails.trans (sepConj_mono hTpidrDup Entails.rfl) ?_
  let sigFrame : SepProp :=
    sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte]
  refine Entails.trans
    (Q := ptsToUninit (ab 0) 160 ∗
      ptsTo (tp + currentThreadIdTlsOff pl) .full (leBytes64 0#64) ∗
      ptsTo (unixGlobalsAddr pl + 4#64) .full [0#8] ∗
      ptsTo (unixGlobalsAddr pl + 16#64) .full (leBytes64 0#64) ∗
      ptsTo (unixGlobalsAddr pl + 80#64) .full (leBytes64 0#64) ∗
      ptsTo (unixGlobalsAddr pl + 88#64) .full (leBytes64 0#64) ∗
      ptsTo (unixGlobalsAddr pl + 96#64) .full (leBytes64 0#64) ∗
      -- casPre
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      -- pollPre
      (stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2) ∗
      -- sigPre
      (sigActionsOwn (fun _ => {}) ∗ sigFrame) ∗
      -- sysPre
      ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
      -- saQ11Pre
      emp ∗
      -- mkPre
      (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
       ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
       ErrnoOwn ∗ sigAltStackOwn {} ∗ physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2) ∗
      -- saS11Pre, saQ7Pre, saS7Pre
      emp ∗ emp ∗ emp ∗
      -- frame
      (tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp ∗
       ptsTo (unixGlobalsAddr pl + 24#64) .full (leBytes64 0#64) ∗
       ptsTo (unixGlobalsAddr pl + 32#64) .full (leBytes64 0#64) ∗
       ptsTo (unixGlobalsAddr pl + 104#64) .full (leBytes64 0#64) ∗
       ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
       ptsTo (cleanupGlobalAddr pl) .full (leBytes32 3#32) ∗
       ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
       P_main ∗ finalRest))
    (by dsimp only [sigFrame, ptsToU64, ptsToU32, ptsToU8]; sep_perm) ?_
  -- Apply langStart_wpInit_to_blk20
  refine langStart_wpInit_to_blk20
    (envCtx := envCtx) (ab := ab) (post := post) (tailPost := tailPost) (onExit := onExit)
    (casSpec := v4CasRelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag)
    (pollSpec := v4PollSpec stdinBytes dq1 dq2 e1 e2)
    (sigSpec := v4SignalSpec pl dqThr thrByte)
    (sysSpec := v4SysconfSpec pl dqLibc)
    (saQ11Spec := v4SigactionQuerySpec 11#64
      (fun a => a LINUX_SIGSEGV = {} ∧ a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {}) sigFrame)
    (mkSpec := v4MakeHandlerSpec vg pl auxvPtr dqLibc dqAuxv auxPairs)
    (saS11Spec := v4SigactionSetSpec pl dqThr thrByte 11#64
      (fun a => a LINUX_SIGSEGV = {} ∧ a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {})
      (fun a => a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {}))
    (saQ7Spec := v4SigactionQuerySpec 7#64
      (fun a => a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {}) sigFrame)
    (saS7Spec := v4SigactionSetSpec pl dqThr thrByte 7#64
      (fun a => a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {})
      (fun a => a LINUX_SIGABRT = {}))
    (casPost := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64)
    (pollPost := stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)
    (sigPost := (∃ₛ acts : BitVec 32 → SigAction,
        ⌜acts LINUX_SIGSEGV = {} ∧ acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
        sigActionsOwn acts) ∗ sigFrame)
    (sysPost := ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64)
    (saQ11Post := (∃ₛ acts : BitVec 32 → SigAction,
        ⌜acts LINUX_SIGSEGV = {} ∧ acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
        sigActionsOwn acts) ∗ sigFrame)
    (mkPost := fun mainAltPtr =>
      ∃ₛ base : BitVec 64,
        ⌜mainAltPtr = base + 4096#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
         base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
        ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
        ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
        ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
        ErrnoOwn ∗ altStackInstalled base auxPairs)
    (saS11Post := (∃ₛ acts : BitVec 32 → SigAction,
        ⌜acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts) ∗ sigFrame)
    (saQ7Post := (∃ₛ acts : BitVec 32 → SigAction,
        ⌜acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn acts) ∗ sigFrame)
    (saS7Post := langStartSigActionsPost ∗ sigFrame)
    rfl rfl rfl hSigpipe0 hAb0Al
    -- Call 0: cas8_relax
    (Or.inl ⟨rfl, rfl, rfl⟩)
    (by
      dsimp only [v4CasRelaxSpec, ptsToU64]
      exact pure_sepConj_intro_left ⟨rfl, rfl, hU96Al⟩ (by sep_perm))
    (fun retVals => by dsimp only [v4CasRelaxSpec]; exact Entails.rfl)
    -- Call 1: poll
    (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    (by
      dsimp only [v4PollSpec, stdioUfdsBs]
      exact pure_sepConj_intro_left ⟨rfl, rfl, by omega, he1, he2⟩ (by sep_perm))
    (fun retVals => by
      dsimp only [v4PollSpec, stdioUfdsBs]
      refine pure_sepConj_elim_left fun hr => ?_
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      exact pure_sepConj_intro_left ⟨hr, by decide⟩ (by sep_perm))
    -- Call 2: signal
    (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    (by
      dsimp only [v4SignalSpec, sigFrame]
      exact pure_sepConj_intro_left ⟨rfl, rfl⟩ (by sep_perm))
    (fun retVals => by
      dsimp only [v4SignalSpec, sigFrame]
      refine pure_sepConj_elim_left fun hr => ?_
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      exact pure_sepConj_intro_left ⟨hr, by decide⟩ (by sep_perm))
    -- Call 3: sysconf
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
    (by dsimp only [v4SysconfSpec]; exact pure_sepConj_intro_left rfl Entails.rfl)
    (fun retVals => by dsimp only [v4SysconfSpec]; exact Entails.rfl)
    -- Call 4a: sigaction query SIGSEGV
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨sigFrame, rfl⟩⟩)))))
    (by
      dsimp only [v4SigactionQuerySpec]
      refine elim_exists_nested fun acts => ?_
      refine Entails.trans
        (Q := ⌜acts LINUX_SIGSEGV = {} ∧ acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
          (ptsTo (ab 0) .full (List.replicate 152 0#8) ∗ sigActionsOwn acts ∗ sigFrame)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hP => ?_
      refine Entails.trans ?_ (sepExists_intro _ acts)
      refine Entails.trans ?_ (sepExists_intro _ (List.replicate 152 0#8))
      exact pure_sepConj_intro_left ⟨rfl, rfl, hAb0Ne, by omega, hP.1, hP, List.length_replicate⟩ (by sep_perm))
    (fun retVals => by
      dsimp only [v4SigactionQuerySpec]
      refine sepExists_elim fun mid => sepExists_elim fun tail => ?_
      refine pure_sepConj_elim_left fun ⟨hr, hMid, hTail⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ mid)
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 0#32))
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hr, hMid, rfl, hTail⟩ (by sep_perm))
    -- Call 5: make_handler
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))
    (by
      dsimp only [v4MakeHandlerSpec, ptsToU8, ptsToU64]
      exact pure_sepConj_intro_left ⟨rfl, hUnixAl, by omega, hAux, hAuxNe, hAuxNw⟩ (by sep_perm))
    (fun retVals => by
      dsimp only [v4MakeHandlerSpec, ptsToU8, ptsToU64]
      refine sepExists_elim fun base => ?_
      refine pure_sepConj_elim_left fun ⟨hr, hMin, hPg, hLim⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ (base + 4096#64))
      refine pure_sepConj_intro_left hr ?_
      refine Entails.trans
        (Q := ptsTo (unixGlobalsAddr pl + 4#64) .full [1#8] ∗
          ptsTo (unixGlobalsAddr pl + 88#64) .full (leBytes64 4096#64) ∗
          (ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
           ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
           ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
           ErrnoOwn ∗ altStackInstalled base auxPairs)) (by dsimp only [ptsToU64]; sep_perm) ?_
      refine sepConj_mono Entails.rfl (sepConj_mono Entails.rfl ?_)
      refine Entails.trans ?_ (sepExists_intro _ base)
      exact pure_sepConj_intro_left ⟨rfl, hMin, hPg, hLim⟩ Entails.rfl)
    -- Call 4b: sigaction set SIGSEGV
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩)))))
    (fun mid11 tail11 hMid11 hTail11 => by
      dsimp only [v4SigactionSetSpec, sigFrame, envCtx, langStartEnvCtx, langStartSymAddr]
      refine elim_exists_nested fun acts => ?_
      refine Entails.trans
        (Q := ⌜acts LINUX_SIGSEGV = {} ∧ acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
          (ptsTo (ab 0) .full (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid11 ++ leBytes32 0x08000004#32 ++ tail11) ∗
           sigActionsOwn acts ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
           ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hP => ?_
      refine Entails.trans ?_ (sepExists_intro _ acts)
      refine Entails.trans ?_
        (sepExists_intro _ (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid11 ++ leBytes32 0x08000004#32 ++ tail11))
      have hLen : (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid11 ++ leBytes32 0x08000004#32 ++ tail11).length = 152 := by
        simp [leBytes64, leBytes32, hMid11, hTail11]
      exact pure_sepConj_intro_left ⟨rfl, rfl, hAb0Ne, by omega, hLen, hP⟩ (by sep_perm))
    (fun retVals => by
      dsimp only [v4SigactionSetSpec, sigFrame]
      refine sepExists_elim fun acts' => sepExists_elim fun actBs => ?_
      refine pure_sepConj_elim_left fun ⟨hr, hLen, hP⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      refine Entails.trans ?_ (sepExists_intro _ actBs)
      refine pure_sepConj_intro_left ⟨hr, hLen⟩ ?_
      refine Entails.trans
        (Q := sigActionsOwn acts' ∗
          (ptsTo (ab 0) .full actBs ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
           ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) (by sep_perm) ?_
      refine Entails.trans (sepConj_mono
        (Entails.trans (pure_sepConj_intro_left hP Entails.rfl)
          (sepExists_intro (fun a => ⌜a LINUX_SIGBUS = {} ∧ a LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn a) acts'))
        Entails.rfl) ?_
      sep_perm)
    -- Call 4c: sigaction query SIGBUS
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inl ⟨sigFrame, rfl⟩))⟩)))))
    (fun bsS11 hLen11 => by
      dsimp only [v4SigactionQuerySpec]
      refine elim_exists_nested fun acts => ?_
      refine Entails.trans
        (Q := ⌜acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
          (ptsTo (ab 0) .full bsS11 ∗ sigActionsOwn acts ∗ sigFrame)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hP => ?_
      refine Entails.trans ?_ (sepExists_intro _ acts)
      refine Entails.trans ?_ (sepExists_intro _ bsS11)
      exact pure_sepConj_intro_left ⟨rfl, rfl, hAb0Ne, by omega, hP.1, hP, hLen11⟩ (by sep_perm))
    (fun retVals => by
      dsimp only [v4SigactionQuerySpec]
      refine sepExists_elim fun mid => sepExists_elim fun tail => ?_
      refine pure_sepConj_elim_left fun ⟨hr, hMid, hTail⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ mid)
      refine Entails.trans ?_ (sepExists_intro _ (leBytes32 0#32))
      refine Entails.trans ?_ (sepExists_intro _ tail)
      exact pure_sepConj_intro_left ⟨hr, hMid, rfl, hTail⟩ (by sep_perm))
    -- Call 4d: sigaction set SIGBUS
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, Or.inr (Or.inr (Or.inr rfl))⟩)))))
    (fun mid7 tail7 hMid7 hTail7 => by
      dsimp only [v4SigactionSetSpec, sigFrame, envCtx, langStartEnvCtx, langStartSymAddr]
      refine elim_exists_nested fun acts => ?_
      refine Entails.trans
        (Q := ⌜acts LINUX_SIGBUS = {} ∧ acts LINUX_SIGABRT = {}⌝ ∗
          (ptsTo (ab 0) .full (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid7 ++ leBytes32 0x08000004#32 ++ tail7) ∗
           sigActionsOwn acts ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
           ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun hP => ?_
      refine Entails.trans ?_ (sepExists_intro _ acts)
      refine Entails.trans ?_
        (sepExists_intro _ (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid7 ++ leBytes32 0x08000004#32 ++ tail7))
      have hLen : (leBytes64 (pl.atomAddr signalHandlerAtomId) ++ mid7 ++ leBytes32 0x08000004#32 ++ tail7).length = 152 := by
        simp [leBytes64, leBytes32, hMid7, hTail7]
      exact pure_sepConj_intro_left ⟨rfl, rfl, hAb0Ne, by omega, hLen, hP⟩ (by sep_perm))
    (fun retVals => by
      dsimp only [v4SigactionSetSpec, sigFrame]
      refine sepExists_elim fun acts' => sepExists_elim fun actBs => ?_
      refine pure_sepConj_elim_left fun ⟨hr, hLen, hP⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ 0#64)
      refine Entails.trans ?_ (sepExists_intro _ actBs)
      refine pure_sepConj_intro_left ⟨hr, hLen⟩ ?_
      refine Entails.trans
        (Q := sigActionsOwn acts' ∗
          (ptsTo (ab 0) .full actBs ∗ sigMaskOwn 0#64 ∗ MuslSigactionGlobals pl ∗
           ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte])) (by sep_perm) ?_
      have hPack : sigActionsOwn acts' ⊢ langStartSigActionsPost := by
        rw [langStartSigActionsPost_def]
        exact Entails.trans (pure_sepConj_intro_left hP Entails.rfl)
          (sepExists_intro (fun a => ⌜a LINUX_SIGABRT = {}⌝ ∗ sigActionsOwn a) acts')
      refine Entails.trans (sepConj_mono hPack Entails.rfl) ?_
      sep_perm)
    -- Continuation at BLK 20
    (fun mainAltStackPtr actBs hActLen => by
      refine Entails.trans
        (Q := (∃ₛ base : BitVec 64,
            ⌜mainAltStackPtr = base + 4096#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
             base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
            ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
            ErrnoOwn ∗ altStackInstalled base auxPairs) ∗
          (ptsTo (ab 0) .full actBs ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
           ptsTo (tp + currentThreadIdTlsOff pl) .full (leBytes64 1#64) ∗
           ptsTo (unixGlobalsAddr pl + 4#64) .full [1#8] ∗
           ptsTo (unixGlobalsAddr pl + 16#64) .full (leBytes64 1#64) ∗
           ptsTo (unixGlobalsAddr pl + 80#64) .full (leBytes64 mainAltStackPtr) ∗
           ptsTo (unixGlobalsAddr pl + 88#64) .full (leBytes64 4096#64) ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
           ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
           stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
           langStartSigActionsPost ∗ sigFrame ∗
           tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp ∗
           ptsTo (unixGlobalsAddr pl + 24#64) .full (leBytes64 0#64) ∗
           ptsTo (unixGlobalsAddr pl + 32#64) .full (leBytes64 0#64) ∗
           ptsTo (unixGlobalsAddr pl + 104#64) .full (leBytes64 0#64) ∗
           ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
           ptsTo (cleanupGlobalAddr pl) .full (leBytes32 3#32) ∗
           ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
           P_main ∗ finalRest)) (by sep_perm) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun base => ?_
      refine Entails.trans
        (Q := ⌜mainAltStackPtr = base + 4096#64 ∧ MMAP_MIN_ADDR ≤ base.toNat ∧
          base.toNat % PAGE_SIZE = 0 ∧ base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo (ab 0) .full actBs ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
           ptsTo (tp + currentThreadIdTlsOff pl) .full (leBytes64 1#64) ∗
           ptsTo (unixGlobalsAddr pl + 4#64) .full [1#8] ∗
           ptsTo (unixGlobalsAddr pl + 16#64) .full (leBytes64 1#64) ∗
           ptsTo (unixGlobalsAddr pl + 80#64) .full (leBytes64 mainAltStackPtr) ∗
           ptsTo (unixGlobalsAddr pl + 88#64) .full (leBytes64 4096#64) ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
           ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
           stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
           ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
           ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
           ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
           ErrnoOwn ∗ altStackInstalled base auxPairs ∗
           langStartSigActionsPost ∗ sigFrame ∗
           tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp ∗
           ptsTo (unixGlobalsAddr pl + 24#64) .full (leBytes64 0#64) ∗
           ptsTo (unixGlobalsAddr pl + 32#64) .full (leBytes64 0#64) ∗
           ptsTo (unixGlobalsAddr pl + 104#64) .full (leBytes64 0#64) ∗
           ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
           ptsTo (cleanupGlobalAddr pl) .full (leBytes32 3#32) ∗
           ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
           P_main ∗ finalRest)) (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hPtrEq, hMin, hPg, hLim⟩ => ?_
      subst hPtrEq
      let onceFrame : SepProp := tpidrOwn .discarded tp ∗ postMainFrame
      let casFrame : SepProp :=
        ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
        ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
        cleanupPost base ∗ postMainFrame
      refine Entails.trans
        (Q := ptsTo (ab 0) .full actBs ∗ ptsToUninit (ab 0 + 152#64) 8 ∗
          ptsTo (unixGlobalsAddr pl + 24#64) .full (leBytes64 0#64) ∗
          ptsTo (unixGlobalsAddr pl + 32#64) .full (leBytes64 0#64) ∗
          ptsTo (unixGlobalsAddr pl + 104#64) .full (leBytes64 0#64) ∗
          ptsTo (vtablePtr + 40#64) dqVt (leBytes64 mainFnAddr) ∗
          -- mainPre (of langStart_wpBlock20)
          (tpidrOwn .discarded tp ∗
           ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
           ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
           ErrnoOwn ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ P_main ∗
           ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
           ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
           ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
           ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
           altStackInstalled base auxPairs ∗
           tpidrOwn .discarded tp ∗
           ptsTo (cleanupGlobalAddr pl) .full (leBytes32 3#32) ∗
           ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id)) ∗
          -- frame (of langStart_wpBlock20)
          (ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
           ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
           ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
           sigFrame ∗ langStartSigActionsPost ∗ finalRest))
        (by dsimp only [ptsToU64, ptsToU32, ptsToU8]; sep_perm) ?_
      refine langStart_wpBlock20
        (envCtx := envCtx) (cfg := { tlsBase := tp }) (ab := ab)
        (post := post) (tailPost := tailPost) (onExit := onExit)
        (mainSpec := v4MainCallbackSpec mainDataPtr retCode mainPre mainPost)
        (onceSpec := v4OnceCallSpec pl (ab 0) base dqLse dqCleanupVtab lseFlag cleanupPre cleanupPost onceFrame)
        (errnoSpec := v4ErrnoSpec tp)
        (cas8AcqSpec := v4CasAcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag casFrame)
        (mainPost := mainPost)
        (mainFrame := mainFrame ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          altStackInstalled base auxPairs ∗
          tpidrOwn .discarded tp ∗
          ptsTo (cleanupGlobalAddr pl) .full (leBytes32 3#32) ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id))
        (cleanupPre := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
          cleanupPre base ∗ onceFrame)
        (cleanupPost := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
          cleanupPost base ∗ onceFrame)
        (errnoPre := tpidrOwn .discarded tp)
        (errnoPost := tpidrOwn .discarded tp)
        (casPre := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗ casFrame)
        (casPost := ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗ casFrame)
        rfl rfl rfl rfl hCleanupAl hActLen hAbNw
        -- main callback
        ⟨rfl, rfl, rfl⟩
        (by
          dsimp only [v4MainCallbackSpec, ptsToU64]
          refine Entails.trans
            (Q := (ptsTo (unixGlobalsAddr pl + 24#64) .full (leBytes64 argcVal) ∗
                   ptsTo (unixGlobalsAddr pl + 32#64) .full (leBytes64 argvVal) ∗
                   tpidrOwn .discarded tp ∗
                   ptsTo (tp + currentThreadIdTlsOff pl) .full (leBytes64 1#64) ∗
                   ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
                   ptsTo (pl.symAddr "__libc" + 0x30#64) dqLibc (leBytes64 4096#64) ∗
                   ErrnoOwn ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ P_main) ∗ _)
            (by sep_perm) ?_
          refine Entails.trans (sepConj_mono hEntryToMain Entails.rfl) ?_
          refine Entails.trans (Q := mainPre ∗ _) (by sep_perm) ?_
          refine sepConj_mono (pure_sepConj_intro_left rfl Entails.rfl) ?_
          sep_perm)
        (fun retVals => by dsimp only [v4MainCallbackSpec]; exact Entails.rfl)
        (by
          refine Entails.trans
            (Q := (mainPost ∗ mainFrame ∗
                   ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
                   ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
                   ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
                   ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
                   altStackInstalled base auxPairs) ∗ _) (by sep_perm) ?_
          refine Entails.trans (sepConj_mono (hMainToCleanup base) Entails.rfl) ?_
          dsimp only [onceFrame, ptsToU64]
          sep_perm)
        -- Once::call
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨rfl, rfl, ab 0, base, onceFrame, hAb0Al8, hMin, hPg, hLim, rfl⟩)))))))
        (by
          dsimp only [v4OnceCallSpec, ptsToU64, ptsToU32, ptsToU8]
          exact pure_sepConj_intro_left ⟨rfl, hCleanupAl, rfl, rfl⟩ (by sep_perm))
        (fun retVals => by
          dsimp only [v4OnceCallSpec, ptsToU64, ptsToU8]
          refine pure_sepConj_elim_left fun hr => ?_
          exact pure_sepConj_intro_left hr (by sep_perm))
        -- cleanupPost -> errnoPre * casPre
        (by dsimp only [onceFrame, casFrame]; sep_perm)
        -- __errno_location
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))))))
        (by dsimp only [v4ErrnoSpec]; exact Entails.rfl)
        (fun retVals => by dsimp only [v4ErrnoSpec]; exact Entails.rfl)
        -- __aarch64_cas8_acq
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, casFrame, rfl⟩))))))))
        (by
          dsimp only [v4CasAcqSpec, ptsToU64]
          exact pure_sepConj_intro_left ⟨rfl, hU104Al⟩ (by sep_perm))
        (fun retVals => by dsimp only [v4CasAcqSpec]; exact Entails.rfl)
        -- final post
        (by
          refine Entails.trans ?_ (hPost base hMin hPg hLim)
          dsimp only [sigFrame, casFrame, ptsToU64]
          sep_perm))

private theorem langStart_ab_facts {minSp : Nat} (hMin : 257 ≤ minSp)
    (hMax : minSp ≤ 0xfffffffffffffff0) {ab : AllocaId → BitVec 64}
    (hAb : FrameChunksAbLayoutMin minSp 256 langStartChunks ab) :
    (ab 0).toNat % 16 = 0 ∧ ab 0 ≠ 0#64 := by
  rcases hAb with ⟨sp0, hAl, hSpGe, hEq⟩
  have hSpGe' : minSp ≤ sp0.toNat := hSpGe hMax
  have h0 : ab 0 = sp0 - 256#64 := by
    rw [hEq, BitVec.sub_eq_add_neg]; rfl
  rw [h0]
  have hlt := sp0.isLt
  have hsub : (sp0 - 256#64).toNat = sp0.toNat - 256 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 256 ≤ sp0.toNat; omega))]; rfl
  refine ⟨by omega, fun hz => ?_⟩
  have h0' : (sp0 - 256#64).toNat = 0 := by rw [hz]; rfl
  omega

/-- Ready-to-instantiate `AbiCallOk` tie-in from `Arm64AbiLowerSoundTermTpidrWithMin` + `langStart_v4_wpFn`.
    Covers all `LangStart` and `LangStartAt` contracts via `FrameChunksAbLayoutMin`. -/
theorem langStart_abiCallOk_of_v4_lower
    {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {tp auxvPtr mainDataPtr vtablePtr mainFnAddr argcVal argvVal : BitVec 64}
    {retCode : BitVec 32}
    {dqLse dqThr dqLibc dqAuxv dqVt dqCleanupVtab dq1 dq2 : Dfrac}
    {lseFlag thrByte : BitVec 8} {auxPairs : List (BitVec 64 × BitVec 64)}
    {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    {mainStack cleanupBodyStack : Nat}
    {mainPre mainPost mainFrame postMainFrame P_main finalRest : SepProp}
    {cleanupPre cleanupPost outPost : BitVec 64 → SepProp}
    (hUnixAl : (unixGlobalsAddr pl).toNat % 8 = 0)
    (hUnixBnd : (unixGlobalsAddr pl).toNat + 112 ≤ 2 ^ 64)
    (hCleanupAl : (cleanupGlobalAddr pl).toNat % 4 = 0)
    (hLower : Arm64AbiLowerSoundTermTpidrWithMin onExit (pl.atomAddr langStartInternalAtom.id) ctx
      (langStartEnvCtx vg pl tp auxvPtr mainDataPtr mainFnAddr retCode
        dqLse dqThr dqLibc dqAuxv dqCleanupVtab dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
        mainPre mainPost cleanupPre cleanupPost)
      cc5_1 (256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))) .sysv
      (FrameChunksAbLayoutMin (256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))) 256 langStartChunks)
      langStart_l2)
    (hEntryToMain :
      (ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
       ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
       tpidrOwn .discarded tp ∗
       ptsToU64 (tp + currentThreadIdTlsOff pl) .full 1#64 ∗
       ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
       ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
       ErrnoOwn ∗ stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗ P_main) ⊢
      mainPre ∗ mainFrame)
    (hMainToCleanup : ∀ base : BitVec 64,
      (mainPost ∗ mainFrame ∗
       ptsToU64 (unixGlobalsAddr pl + 80#64) .full (base + 4096#64) ∗
       ptsToU64 (unixGlobalsAddr pl + 88#64) .full 4096#64 ∗
       ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
       ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
       altStackInstalled base auxPairs) ⊢
      ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
      ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
      ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
      cleanupPre base ∗ postMainFrame)
    (hOutPost : ∀ base : BitVec 64,
      MMAP_MIN_ADDR ≤ base.toNat → base.toNat % PAGE_SIZE = 0 →
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT →
      (tpidrOwn .discarded tp ∗
       ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
       ptsToU32 (cleanupGlobalAddr pl) .full 0#32 ∗
       ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
       ptsToU8 (unixGlobalsAddr pl + 4#64) .full 1#8 ∗
       ptsToU64 (unixGlobalsAddr pl + 16#64) .full 1#64 ∗
       ptsToU64 (unixGlobalsAddr pl + 24#64) .full argcVal ∗
       ptsToU64 (unixGlobalsAddr pl + 32#64) .full argvVal ∗
       ptsToU64 (unixGlobalsAddr pl + 96#64) .full 1#64 ∗
       ptsToU64 (unixGlobalsAddr pl + 104#64) .full (tp - 0xa4#64) ∗
       ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
       MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
       sigMaskOwn 0#64 ∗ langStartSigActionsPost ∗
       cleanupPost base ∗ postMainFrame ∗ finalRest) ⊢
      outPost base) :
    AbiCallOk onExit (pl.atomAddr langStartInternalAtom.id) ctx
      { stackNeed := 256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))
        pre := fun rb =>
          ⌜rb.x0 = mainDataPtr ∧ rb.x1 = vtablePtr ∧ rb.x2 = argcVal ∧ rb.x3 = argvVal ∧
           rb.x4.truncate 32 = 0#32 ∧
           (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
           (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
           (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          tpidrOwn .discarded tp ∗
          ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
          ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
          MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
          ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
          ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
          ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗
          ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗
          ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
          ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
          ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
          stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
          ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
          physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2 ∗ P_main ∗ finalRest
        post := fun _ rb' =>
          ⌜rb'.x0 = retCode.signExtend 64⌝ ∗
          ∃ₛ base : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
             base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
            tpidrOwn .discarded tp ∗ outPost base } .sysv := by
  by_cases hMax : 256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack)) ≤ 0xfffffffffffffff0
  rotate_left
  · rw [AbiCallOk.def_iff]
    intro rb cap hsp hcap
    have hPeek : StackBelow rb.sp cap ⊢ (⌜cap ≤ rb.sp.toNat⌝ ∗ StackBelow rb.sp cap) := by
      unfold StackBelow
      exact pure_sepConj_elim_left fun h =>
        pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
    refine Reaches.mono_pre
      (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_left _ hPeek)))
        (by sep_perm : _ ⊢ ⌜cap ≤ rb.sp.toNat⌝ ∗ _)) ?_
    refine Reaches.pure_left fun hCapLeSp => ?_
    dsimp only at hcap
    have hlt := rb.sp.isLt
    exact False.elim (by omega)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 5 1
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4] =>
            ⌜x0 = mainDataPtr ∧ x1 = vtablePtr ∧ x2 = argcVal ∧ x3 = argvVal ∧
             x4.truncate 32 = 0#32 ∧
             (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
             (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
             (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
            ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
            MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
            ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
            ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
            ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
            ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
            ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗
            ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
            ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗
            ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
            ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗
            ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
            ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗
            ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
            ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
            ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
            stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
            ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
            physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2 ∗ P_main ∗ finalRest
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 (retCode.signExtend 64)]⌝ ∗
        ∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
          outPost base }
  have hBase := abiCallOk_of_abiLowerSoundTermTpidrWithMin_withTpidr tp v4Spec hLower fun args ab hAb => by
    obtain ⟨hAbAl, hAbNe⟩ := langStart_ab_facts
      (by change 257 ≤ 256 + max 544 (max mainStack (96 + cleanupBodyStack)); omega) hMax hAb
    dsimp only [v4Spec]
    split
    · rename_i x0 x1 x2 x3 x4
      refine Entails.trans
        (Q := ⌜x0 = mainDataPtr ∧ x1 = vtablePtr ∧ x2 = argcVal ∧ x3 = argvVal ∧
          x4.truncate 32 = 0#32 ∧
          (e1.kind = .stdio ∨ e1.kind = .localFile) ∧ (e2.kind = .stdio ∨ e2.kind = .localFile) ∧
          (lookupAuxvFirst auxPairs 51#64).toNat ≤ altStackAuxBound vg ∧
          (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          (tpidrOwn .discarded tp ∗
           ptsToU64 (tp + currentThreadIdTlsOff pl) .full 0#64 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag ∗
           MuslSigactionGlobals pl ∗ ptsTo (pl.symAddr "__libc" + 1#64) dqThr [thrByte] ∗
           ptsToU64 (pl.symAddr "__libc" + 8#64) dqLibc auxvPtr ∗
           ptsToU64 (pl.symAddr "__libc" + 0x30#64) dqLibc 4096#64 ∗
           ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
           ptsToU64 (vtablePtr + 40#64) dqVt mainFnAddr ∗
           ptsToU8 (unixGlobalsAddr pl + 4#64) .full 0#8 ∗
           ptsToU64 (unixGlobalsAddr pl + 16#64) .full 0#64 ∗
           ptsToU64 (unixGlobalsAddr pl + 24#64) .full 0#64 ∗
           ptsToU64 (unixGlobalsAddr pl + 32#64) .full 0#64 ∗
           ptsToU64 (unixGlobalsAddr pl + 80#64) .full 0#64 ∗
           ptsToU64 (unixGlobalsAddr pl + 88#64) .full 0#64 ∗
           ptsToU64 (unixGlobalsAddr pl + 96#64) .full 0#64 ∗
           ptsToU64 (unixGlobalsAddr pl + 104#64) .full 0#64 ∗
           ptsToU32 (cleanupGlobalAddr pl) .full 3#32 ∗
           ptsToU64 (cleanupVtableAddr pl + 0x20#64) dqCleanupVtab (pl.atomAddr rtCleanupClosureAtom.id) ∗
           stdinStream stdinBytes ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2 ∗
           ErrnoOwn ∗ sigActionsOwn (fun _ => {}) ∗ sigMaskOwn 0#64 ∗ sigAltStackOwn {} ∗
           physMem (altStackTotalPgLen auxPairs) ∗ vaSlotsAt vg 2 ∗ P_main ∗ finalRest ∗
           allocaRes langStart_l2.allocas ab))
        (by sep_perm) ?_
      refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx2, hx3, hx4, he1, he2, hAux, hAuxNe, hAuxNw⟩ => ?_
      subst hx0 hx1 hx2 hx3
      exact langStart_v4_wpFn (vg := vg) (pl := pl) (onExit := fun out _ => onExit out)
        (tp := tp) (auxvPtr := auxvPtr) (mainDataPtr := x0) (vtablePtr := x1)
        (mainFnAddr := mainFnAddr) (argcVal := x2) (argvVal := x3) (sigpipeVal := x4)
        (retCode := retCode) (dqLse := dqLse) (dqThr := dqThr) (dqLibc := dqLibc)
        (dqAuxv := dqAuxv) (dqVt := dqVt) (dqCleanupVtab := dqCleanupVtab)
        (dq1 := dq1) (dq2 := dq2) (lseFlag := lseFlag) (thrByte := thrByte)
        (auxPairs := auxPairs) (stdinBytes := stdinBytes) (e1 := e1) (e2 := e2)
        (mainPre := mainPre) (mainPost := mainPost) (mainFrame := mainFrame)
        (postMainFrame := postMainFrame) (P_main := P_main) (finalRest := finalRest)
        (cleanupPre := cleanupPre) (cleanupPost := cleanupPost)
        (post := v4Spec.post [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4])
        (tailPost := v4Spec.post [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3, .int .w64 x4])
        (ab := ab)
        hx4 hUnixAl hUnixBnd hCleanupAl he1 he2 hAux hAuxNe hAuxNw hAbAl hAbNe
        hEntryToMain hMainToCleanup
        (fun base hMin hPg hLim => by
          dsimp only [v4Spec]
          refine pure_sepConj_intro_left rfl ?_
          refine Entails.trans ?_ (sepExists_intro _ base)
          exact pure_sepConj_intro_left ⟨hMin, hPg, hLim⟩ (hOutPost base hMin hPg hLim))
    · exact pure_sepConj_elim_left False.elim
  refine AbiCallOk.conseq
    (spec := { stackNeed := 256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))
               pre := fun rb => tpidrOwn .discarded tp ∗ v4Spec.pre (readCallConvArgs cc5_1 rb)
               post := fun rb rb' => tpidrOwn .discarded tp ∗
                 v4Spec.post (readCallConvArgs cc5_1 rb) (readCallConvRets cc5_1 rb') })
    (Nat.le_refl _) (fun rb => ?_) (fun rb rb' => ?_) hBase
  · dsimp only; simp only [readArgs_cc5_1, v4Spec]
    sep_perm
  · dsimp only; simp only [readRets_cc5_1, v4Spec]
    refine Entails.trans
      (Q := ⌜([Val.int .w64 rb'.x0] : List Val) = [.int .w64 (retCode.signExtend 64)]⌝ ∗
        ((∃ₛ base : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
             base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT⌝ ∗
            outPost base) ∗ tpidrOwn .discarded tp))
      (by sep_perm) ?_
    refine pure_sepConj_elim_left fun hr => ?_
    have hr0 : rb'.x0 = retCode.signExtend 64 := by
      injection hr with h1 _; injection h1
    refine pure_sepConj_intro_left hr0 ?_
    rw [sepExists_sepConj_left]; refine sepExists_mono fun base => ?_
    sep_perm

/-- End-to-end machine-checked composition of `langStart_lower_l2` with `langStartEnvCtx`
    and all 9 direct + 1 indirect callee `AbiCallOk` contracts. -/
theorem langStart_lower_envCtx
    {vg : VaGranularity} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {tp auxvPtr mainDataPtr mainFnAddr : BitVec 64} {retCode : BitVec 32}
    {dqLse dqThr dqLibc dqAuxv dqCleanupVtab dq1 dq2 : Dfrac}
    {lseFlag thrByte : BitVec 8} {auxPairs : List (BitVec 64 × BitVec 64)}
    {stdinBytes : List (BitVec 8)} {e1 e2 : FdEntry}
    (mainStack cleanupBodyStack : Nat)
    {mainPre mainPost : SepProp} {cleanupPre cleanupPost : BitVec 64 → SepProp}
    (hCode : ctx ⊢ CodeAtomLoaded langStartInternalAtom pl)
    (hven_7c : pl.veneerAt langStartInternalAtom.id 0x7c = none)
    (hven_b4 : pl.veneerAt langStartInternalAtom.id 0xb4 = none)
    (hven_248 : pl.veneerAt langStartInternalAtom.id 0x248 = none)
    (hven_258 : pl.veneerAt langStartInternalAtom.id 0x258 = none)
    (hven_290 : pl.veneerAt langStartInternalAtom.id 0x290 = none)
    (hven_2d8 : pl.veneerAt langStartInternalAtom.id 0x2d8 = none)
    (hven_308 : pl.veneerAt langStartInternalAtom.id 0x308 = none)
    (hven_318 : pl.veneerAt langStartInternalAtom.id 0x318 = none)
    (hven_374 : pl.veneerAt langStartInternalAtom.id 0x374 = none)
    (hven_560 : pl.veneerAt langStartInternalAtom.id 0x560 = none)
    (hven_3a8 : pl.veneerAt langStartInternalAtom.id 0x3a8 = none)
    (hven_3c0 : pl.veneerAt langStartInternalAtom.id 0x3c0 = none)
    (hCasRelax : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_relax") ctx
      (aarch64Cas8RelaxSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hPoll : AbiCallOk onExit (pl.symAddr "poll") ctx
      (pollStdioSpec stdioUfdsBs stdinBytes dq1 dq2 e1 e2))
    (hSignal : AbiCallOk onExit (pl.symAddr "signal") ctx
      (signalSpec pl dqThr thrByte (fun _ => {})))
    (hSysconf : AbiCallOk onExit (pl.symAddr "sysconf") ctx
      (sysconfPagesizeSpec (pl.symAddr "__libc") dqLibc))
    (hSaQuery : ∀ acts : BitVec 32 → SigAction,
      AbiCallOk onExit (pl.symAddr "sigaction") ctx (sigactionQueryOldOwnUninitSpec acts))
    (hSaSet : ∀ (acts : BitVec 32 → SigAction) (actBs : List (BitVec 8)),
      AbiCallOk onExit (pl.symAddr "sigaction") ctx
        (sigactionSetNullSpec pl dqThr .full thrByte acts actBs))
    (hMake : AbiCallOk onExit (pl.atomAddr makeHandlerAtom.id) ctx
      (makeHandlerMainSpecAt vg pl (pl.symAddr "__libc") auxvPtr .full .full dqLibc dqAuxv auxPairs))
    (hOnce : ∀ (ab0 base : BitVec 64),
      ab0.toNat % 8 = 0 → MMAP_MIN_ADDR ≤ base.toNat → base.toNat % PAGE_SIZE = 0 →
      base.toNat + altStackTotalPgLen auxPairs ≤ USER_VA_LIMIT →
      AbiCallOk onExit (pl.symAddr onceCallSym) ctx
        (onceCallIncompleteSpec (pl.symAddr "__aarch64_have_lse_atomics")
          (cleanupGlobalAddr pl) ab0 (cleanupVtableAddr pl) (pl.atomAddr rtCleanupClosureAtom.id)
          (dfracHalf dqLse) dqCleanupVtab lseFlag cleanupBodyStack
          (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 1#8 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPre base)
          (ptsToU64 ab0 .full (ab0 + 156#64) ∗ ptsToU8 (ab0 + 156#64) .full 0#8 ∗
           ptsToU8 (pl.symAddr "__aarch64_have_lse_atomics") (dfracHalf dqLse) lseFlag ∗ cleanupPost base)))
    (hErrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hCasAcq : AbiCallOk onExit (pl.symAddr "__aarch64_cas8_acq") ctx
      (aarch64Cas8AcqSpec (pl.symAddr "__aarch64_have_lse_atomics") dqLse lseFlag 0#64))
    (hMain : AbiCallOk onExit mainFnAddr ctx
      { stackNeed := mainStack
        pre := fun rb => ⌜rb.x0 = mainDataPtr⌝ ∗ mainPre
        post := fun _ rb' => ⌜rb'.x0.truncate 32 = retCode⌝ ∗ mainPost }) :
    Arm64AbiLowerSoundTermTpidrWithMin onExit (pl.atomAddr langStartInternalAtom.id) ctx
      (langStartEnvCtx vg pl tp auxvPtr mainDataPtr mainFnAddr retCode
        dqLse dqThr dqLibc dqAuxv dqCleanupVtab dq1 dq2 lseFlag thrByte auxPairs stdinBytes e1 e2
        mainPre mainPost cleanupPre cleanupPost)
      cc5_1 (256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))) .sysv
      (FrameChunksAbLayoutMin (256 + Nat.max 544 (Nat.max mainStack (96 + cleanupBodyStack))) 256 langStartChunks)
      langStart_l2 := by
  have ⟨hDirect, hInd⟩ := langStart_envCtx_calls_ok (vg := vg) (onExit := onExit) (pl := pl)
    (ctx := ctx) (tp := tp) (auxvPtr := auxvPtr) (mainDataPtr := mainDataPtr)
    (mainFnAddr := mainFnAddr) (retCode := retCode) (dqLse := dqLse) (dqThr := dqThr)
    (dqLibc := dqLibc) (dqAuxv := dqAuxv) (dqCleanupVtab := dqCleanupVtab)
    (dq1 := dq1) (dq2 := dq2) (lseFlag := lseFlag) (thrByte := thrByte)
    (auxPairs := auxPairs) (stdinBytes := stdinBytes) (e1 := e1) (e2 := e2)
    (mainStack := mainStack) (cleanupBodyStack := cleanupBodyStack)
    (mainPre := mainPre) (mainPost := mainPost) (cleanupPre := cleanupPre) (cleanupPost := cleanupPost)
    hCasRelax hPoll hSignal hSysconf hSaQuery hSaSet hMake hOnce hErrno hCasAcq
  refine langStart_lower_l2 mainStack cleanupBodyStack hCode
    hven_7c hven_b4 hven_248 hven_258 hven_290 hven_2d8 hven_308 hven_318 hven_374 hven_560 hven_3a8 hven_3c0
    rfl rfl rfl rfl rfl rfl
    (fun spec h => by
      have h0 := (hDirect { sym := 0, target := TargetRef.sym "__aarch64_cas8_relax" false, addend := 0, ccId := 16, stackNeed := 0, flavor := .sysv }
        cc3_1 (CallSig.c 3 1 0 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h0)
    (fun spec h => by
      have h1 := (hDirect { sym := 1, target := TargetRef.sym "poll" false, addend := 0, ccId := 16, stackNeed := 64, flavor := .sysv }
        cc3_1 (CallSig.c 3 1 64 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h1)
    (fun spec h => by
      have h2 := (hDirect { sym := 2, target := TargetRef.sym "signal" false, addend := 0, ccId := 11, stackNeed := 544, flavor := .sysv }
        cc2_1 (CallSig.c 2 1 544 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h2)
    (fun spec h => by
      have h3 := (hDirect { sym := 3, target := TargetRef.sym "sysconf" false, addend := 0, ccId := 6, stackNeed := 400, flavor := .sysv }
        cc1_1 (CallSig.c 1 1 400 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h3)
    (fun spec h => by
      have h4 := (hDirect { sym := 4, target := TargetRef.sym "sigaction" false, addend := 0, ccId := 16, stackNeed := 224, flavor := .sysv }
        cc3_1 (CallSig.c 3 1 224 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h4)
    (fun spec h => by
      have h5 := (hDirect { sym := 5, target := TargetRef.atom { unit := "std", idx := 62 } 0, addend := 0, ccId := 6, stackNeed := 208, flavor := .sysv }
        cc1_1 (CallSig.c 1 1 208 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      have hTgt : pl.resolveTarget (TargetRef.atom { unit := "std", idx := 62 } 0) 0 =
          pl.atomAddr makeHandlerAtom.id := by
        simp only [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero]; rfl
      rw [hTgt] at h5; exact h5)
    (fun spec h => by
      have h6 := (hDirect { sym := 6, target := TargetRef.sym onceCallSym false, addend := 0, ccId := 25, stackNeed := 96, flavor := .sysv }
        cc5_0 (CallSig.c 5 0 (96 + cleanupBodyStack) .sysv) spec (by simp [langStart_hints, onceCallSym]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h6)
    (fun spec h => by
      have h7 := (hDirect { sym := 7, target := TargetRef.sym "__errno_location" false, addend := 0, ccId := 1, stackNeed := 0, flavor := .sysv }
        cc0_1 (CallSig.c 0 1 0 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h7)
    (fun spec h => by
      have h8 := (hDirect { sym := 8, target := TargetRef.sym "__aarch64_cas8_acq" false, addend := 0, ccId := 16, stackNeed := 0, flavor := .sysv }
        cc3_1 (CallSig.c 3 1 0 .sysv) spec (by simp [langStart_hints]) rfl rfl h).2
      simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, BitVec.add_zero] using h8)
    (fun fnPtr spec h =>
      hInd { off := 912, ccId := 6, stackNeed := 0, flavor := .sysv }
        cc1_1 (CallSig.c 1 1 mainStack .sysv) fnPtr spec (by simp [langStart_hints]) rfl rfl h hMain)

end

end VerifiedLibraries.RustStd.RtV4
