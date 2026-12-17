/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Startup.InitDummy
import VerifiedLibraries.MuslRust.Proofs.V4.StartupExitV4

/-!
# MuslRust `libc_start_init` Proof (`VerifiedLibraries.MuslRust.Proofs.Startup.LibcStartInit`)

ProofLib V4 verification of GCC-compiled `libc_start_initAtom` (`libc_start_init` /
`__libc_start_init`) for a 3-entry `.init_array` (`initArrStart .. initArrStart + 24#64`):
1. Calls `_init` (`crtInitCtx`, `initFiniNoopSpec`, `stackNeed = 16`).
2. Loads frozen GOT slots for `__init_array_start` and `__init_array_end`.
3. Unrolls the 3 indirect constructor calls `blr x0` (`fn0`, `fn1`, `fn2`), threading arbitrary
   polymorphic spatial state `P0 → P1 → P2 → P3`, and returns cleanly at `initArrStart + 24#64`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.MuslRust

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.ObjLink
open VerifiedLibraries.MuslRust.V4

/-- Persistent code, GOT, and read-only `.init_array` table context for `libc_start_initAtom`. -/
@[expose] def libcStartInitRustCtx (pl : LinkPlacement)
    (initArrStart fn0 fn1 fn2 : BitVec 64) : SepProp :=
  CodeAtomLoaded libc_start_initAtom pl ∗
  crtInitCtx pl ∗
  GotSlotFrozen pl (.sym "__init_array_start" true) ∗
  GotSlotFrozen pl (.sym "__init_array_end" true) ∗
  ptsTo initArrStart .discarded (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2)

instance instSepPersistentLibcStartInitRustCtx (pl : LinkPlacement)
    (initArrStart fn0 fn1 fn2 : BitVec 64) :
    SepPersistent (libcStartInitRustCtx pl initArrStart fn0 fn1 fn2) := by
  unfold libcStartInitRustCtx
  infer_instance

/-- AAPCS64 contract for `libc_start_init`: allocates a 32-byte frame, runs `_init` (`16` B) and
    the 3 `.init_array` entries (each needing at most `sNeed` bytes of stack), transitioning
    `P0` to `P3`. -/
@[expose] def libcStartInitRustSpec (sNeed : Nat) (P0 P3 : SepProp) : AbiSpec where
  stackNeed := 32 + max 16 sNeed
  pre := fun _ => P0
  post := fun _ _ => P3

#derive_abi_frames libcStartInitRustSpec

/-- Atom-level `BLR` call rule with `FrameX30`, automatic spatial framing (`hperm` via
    `sep_cancel`), and local state transition `P_cur → P_next` at a non-relocated `CodeAtom` offset. -/
theorem step_atom_blr_at {onExit : ProcessOutcome → Prop}
    {ctx G P_cur P_next R_sub R_frame : SepProp} [SepPersistent ctx]
    {atom : CodeAtom} {pl : LinkPlacement} {off : Nat}
    {rn : Reg} {entry : BitVec 64} {rb : MachineRegs} {cap : Nat}
    {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hx30 : spec.FrameX30)
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hcap : spec.stackNeed ≤ cap)
    (hpre : ∀ rb0, P_cur ⊢ spec.pre rb0 ∗ R_sub)
    (hpost : ∀ rb0 rb', CalleeSavedPreserved rb0 rb' → (spec.post rb0 rb' ∗ R_sub) ⊢ P_next)
    (hok : AbiCallOk onExit entry ctx spec)
    (hoff_align : off % 4 = 0 := by decide)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs off = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : Arm64.decode (word32OfBytesLE atom.bytes off) = some (.blr rn) := by decide)
    (hperm : G ⊢ ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ P_cur ∗ R_frame)
    (htarget : rb.readReg64 rn = entry)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcont : ∀ rb', CalleeSavedPreserved rb rb' →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 (off + 4))
        (ctx ∗ regsOwn rb' ∗ StackBelow rb'.sp cap ∗ P_next ∗ R_frame)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) G post :=
  Reaches.mono_pre hperm (v4_blr_step hx30 hctx hcap hpre hpost hok
    hoff_align hoff_bound hnone halign_atom hdec htarget hsp hcont)

private theorem init_arr_lt_end {base : BitVec 64} {off : Nat}
    (hbound : base.toNat + 24 < 2 ^ 64) (hoff : off < 24) :
    ¬ (base + 24#64 ≤ base + BitVec.ofNat 64 off) := by
  intro hle
  have h24 : (24#64 : BitVec 64).toNat = 24 := rfl
  have hoff_val : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h1 : (base + 24#64).toNat = base.toNat + 24 := by
    rw [BitVec.toNat_add, h24, Nat.mod_eq_of_lt hbound]
  have h2 : (base + BitVec.ofNat 64 off).toNat = base.toNat + off := by
    rw [BitVec.toNat_add, hoff_val, Nat.mod_eq_of_lt (by omega)]
  have hle_nat : (base + 24#64).toNat ≤ (base + BitVec.ofNat 64 off).toNat :=
    BitVec.le_def.mp hle
  omega

private theorem init_arr_split3 (base fn0 fn1 fn2 : BitVec 64) :
    ptsTo base .discarded (leBytes64 fn0 ++ leBytes64 fn1 ++ leBytes64 fn2) ⊢
      ptsToU64 base .discarded fn0 ∗
      ptsToU64 (base + 8#64) .discarded fn1 ∗
      ptsToU64 (base + 16#64) .discarded fn2 := by
  rw [List.append_assoc, ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  have hlen0 : (leBytes64 fn0).length = 8 := AtomSep.Pure.leBytes64_length fn0
  rw [hlen0]
  change (ptsToU64 base .discarded fn0 ∗
      ptsTo (base + 8#64) .discarded (leBytes64 fn1 ++ leBytes64 fn2)) ⊢ _
  rw [ptsTo_append (by simp [AtomSep.Pure.leBytes64_length])]
  have hlen1 : (leBytes64 fn1).length = 8 := AtomSep.Pure.leBytes64_length fn1
  have hadd16 : (base + 8#64) + BitVec.ofNat 64 (leBytes64 fn1).length = base + 16#64 := by
    rw [hlen1, BitVec.add_assoc]; rfl
  rw [hadd16]
  sep_perm

private theorem init_loop_iter_v4 {onExit : ProcessOutcome → Prop}
    {ctx P_cur P_next R_sub R_frame : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {rb0 rb : MachineRegs} {cap : Nat}
    {cur endAddr fnPtr : BitVec 64} {spec : AbiSpec} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded libc_start_initAtom pl)
    (hslot : ctx ⊢ ptsToU64 cur .discarded fnPtr)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hMid : StartupSavedMid rb0 rb)
    (hX19 : rb.x19 = cur) (hX20 : rb.x20 = endAddr)
    (hLt : ¬ (endAddr ≤ cur))
    (hcap : spec.stackNeed ≤ cap) (hx30 : spec.FrameX30)
    (hfn : AbiCallOk onExit fnPtr ctx spec)
    (hpre : ∀ rb', P_cur ⊢ spec.pre rb' ∗ R_sub)
    (hpost : ∀ rb' rb'', CalleeSavedPreserved rb' rb'' → (spec.post rb' rb'' ∗ R_sub) ⊢ P_next)
    (hcont : ∀ rb', StartupSavedMid rb0 rb' → rb'.x19 = cur + 8#64 → rb'.x20 = endAddr →
      Reaches onExit (pl.atomAddr libc_start_initAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb' ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_next ∗ R_frame)
        post) :
    Reaches onExit (pl.atomAddr libc_start_initAtom.id + 0x20#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_cur ∗ R_frame)
      post := by
  have hStep := libc_start_init_loop_step_reaches_v4 (onExit := onExit) pl rb0 rb fnPtr hMid
    (by rw [hX19, hX20]; exact hLt)
  have hCtxStep : ctx ⊢ ctx ∗ (CodeAtomLoaded libc_start_initAtom pl ∗ ptsToU64 rb.x19 .discarded fnPtr) := by
    rw [hX19]
    have hPair : ctx ⊢ CodeAtomLoaded libc_start_initAtom pl ∗ ptsToU64 cur .discarded fnPtr :=
      Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hcode hslot)
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hPair)
  refine Reaches.mono_pre
    (P' := ((CodeAtomLoaded libc_start_initAtom pl ∗ ptsToU64 rb.x19 .discarded fnPtr) ∗ regsOwn rb) ∗
      (ctx ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_cur ∗ R_frame))
    (by refine Entails.trans (sepConj_mono_left _ hCtxStep) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hStep) fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr libc_start_initAtom.id + 0x2c#64⌝ ∗
      ((∃ₛ rb1 : MachineRegs,
        ⌜StartupSavedMid rb0 rb1 ∧ rb1.x0 = fnPtr ∧ rb1.x19 = rb.x19 + 8#64 ∧ rb1.x20 = rb.x20⌝ ∗
        regsOwn rb1) ∗ (ctx ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_cur ∗ R_frame)))
    (by sep_perm) (Reaches.pure_left fun hPc1 => ?_)
  subst hPc1
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb0 rb1 ∧ rb1.x0 = fnPtr ∧ rb1.x19 = rb.x19 + 8#64 ∧ rb1.x20 = rb.x20⌝ ∗
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_cur ∗ R_frame))
    (by sep_perm) (Reaches.pure_left fun ⟨hMid1, hX0_1, hX19_1, hX20_1⟩ => ?_)
  rw [← hMid1.1]
  refine v4_blr_step (atom := libc_start_initAtom) (off := 0x2c) (rn := .gpr 0#5)
    hx30 hcode hcap hpre hpost hfn (by decide) (by decide) (by decide) (by decide) (by decide)
    hX0_1 (hMid1.sp_mod16 hsp0) fun rb2 hCs2 => ?_
  have hMid2 := hMid1.trans_cs hCs2
  rw [hMid2.1]
  have hBack := startup_back_branch_reaches_v4 (onExit := onExit) libc_start_initAtom pl 0x30 rb0 rb2 hMid2
  have hCtxCode : ctx ⊢ ctx ∗ CodeAtomLoaded libc_start_initAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode)
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_start_initAtom pl ∗ regsOwn rb2) ∗
      (ctx ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_next ∗ R_frame))
    (by refine Entails.trans (sepConj_mono_left _ hCtxCode) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hBack) fun pc2 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc2 = pl.atomAddr libc_start_initAtom.id + 0x20#64⌝ ∗
      ((∃ₛ rb3 : MachineRegs,
        ⌜StartupSavedMid rb0 rb3 ∧ rb3.x19 = rb2.x19 ∧ rb3.x20 = rb2.x20⌝ ∗
        regsOwn rb3) ∗ (ctx ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_next ∗ R_frame)))
    (by sep_perm) (Reaches.pure_left fun hPc2 => ?_)
  subst hPc2
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb3 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb0 rb3 ∧ rb3.x19 = rb2.x19 ∧ rb3.x20 = rb2.x20⌝ ∗
      (ctx ∗ regsOwn rb3 ∗ StackBelow (rb0.sp - 32#64) cap ∗ P_next ∗ R_frame))
    (by sep_perm) (Reaches.pure_left fun ⟨hMid3, hX19_3, hX20_3⟩ => ?_)
  exact hcont rb3 hMid3
    (by rw [hX19_3, hCs2.x19_eq, hX19_1, hX19])
    (by rw [hX20_3, hCs2.x20_eq, hX20_1, hX20])

private theorem libc_start_init_adrp1_ok :
    checkMuslAtomSingleAdrpGot libc_start_initAtom cc0_0
      { frameSize := 32, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__init_array_start" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__init_array_end" true }],
        blocks := [] }
      0x0c
      { locMap := [(.x 29, 0)], spOffset := -32, savedMap := startupSavedX19X20,
        retState := .spilled (-24) .w64, spills := [] }
      [.pure (.symAddr 11 0) [], .pure (.symAddr 13 0) []] =
      some ({ locMap := [(.x 19, 0), (.x 29, 1)], spOffset := -32, savedMap := startupSavedX19X20,
              retState := .spilled (-24) .w64, spills := [] },
            [.pure (.symAddr 13 0) []]) := rfl

private theorem libc_start_init_adrp2_ok :
    checkMuslAtomSingleAdrpGot libc_start_initAtom cc0_0
      { frameSize := 32, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__init_array_start" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__init_array_end" true }],
        blocks := [] }
      0x10
      { locMap := [(.x 19, 0), (.x 29, 1)], spOffset := -32, savedMap := startupSavedX19X20,
        retState := .spilled (-24) .w64, spills := [] }
      [.pure (.symAddr 13 0) []] =
      some ({ locMap := [(.x 20, 0), (.x 19, 1), (.x 29, 2)], spOffset := -32,
              savedMap := startupSavedX19X20, retState := .spilled (-24) .w64, spills := [] },
            []) := rfl

private theorem libc_start_init_ldr1_ok :
    checkMuslAtomSingleGotLdr libc_start_initAtom midCc
      { frameSize := 0, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__init_array_start" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__init_array_end" true }],
        blocks := [] }
      0x18
      { locMap := [(.x 20, 0), (.x 19, 1)], spOffset := 0, savedMap := startupMidSaved,
        retState := .inReg, spills := [] }
      [.pure (.symAddr 11 0) [], .pure (.cmp .eq .w64) [2, 0], .assert 0, .pure (.symAddr 10 0) [],
       .pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []] =
      some ({ locMap := [(.x 19, 0), (.x 20, 3)], spOffset := 0, savedMap := startupMidSaved,
              retState := .inReg, spills := [] },
            [.pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []]) := rfl

private theorem libc_start_init_ldr2_ok :
    checkMuslAtomSingleGotLdr libc_start_initAtom midCc
      { frameSize := 0, maxCalleeStack := 0, chunks := [],
        gotRefs := [{ sym := 10, gotPageSym := 11, target := .sym "__init_array_start" true },
                    { sym := 12, gotPageSym := 13, target := .sym "__init_array_end" true }],
        blocks := [] }
      0x1c
      { locMap := [(.x 19, 0), (.x 20, 3)], spOffset := 0, savedMap := startupMidSaved,
        retState := .inReg, spills := [] }
      [.pure (.symAddr 13 0) [], .pure (.cmp .eq .w64) [4, 0], .assert 0, .pure (.symAddr 12 0) []] =
      some ({ locMap := [(.x 20, 0), (.x 19, 3)], spOffset := 0, savedMap := startupMidSaved,
              retState := .inReg, spills := [] },
            []) := rfl

private theorem libc_start_init_setup_v4 {onExit : ProcessOutcome → Prop}
    {ctx P0 : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {initArrStart : BitVec 64} {sNeed : Nat}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hcode_self : ctx ⊢ CodeAtomLoaded libc_start_initAtom pl)
    (hcrt_init : ctx ⊢ crtInitCtx pl)
    (hgot_start : ctx ⊢ GotSlotFrozen pl (.sym "__init_array_start" true))
    (hgot_end : ctx ⊢ GotSlotFrozen pl (.sym "__init_array_end" true))
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none)
    (harr_start : pl.symAddr "__init_array_start" = initArrStart)
    (harr_end : pl.symAddr "__init_array_end" = initArrStart + 24#64)
    (hsp : rb.sp.toNat % 16 = 0)
    (hcont : 32 ≤ rb.sp.toNat → ∀ rb3 : MachineRegs,
      StartupSavedMid rb rb3 → rb3.x19 = initArrStart → rb3.x20 = initArrStart + 24#64 →
      Reaches onExit (pl.atomAddr libc_start_initAtom.id + 0x20#64)
        (ctx ∗ regsOwn rb3 ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗
          P0 ∗ StartupSpillSlots rb)
        post) :
    Reaches onExit (pl.atomAddr libc_start_initAtom.id)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + max 16 sNeed) ∗ P0)
      post := by
  have hctx_got : ctx ⊢ ctx ∗ (CodeAtomLoaded libc_start_initAtom pl ∗
      GotSlotFrozen pl (.sym "__init_array_start" true) ∗
      GotSlotFrozen pl (.sym "__init_array_end" true)) := by
    have h1 : ctx ⊢ CodeAtomLoaded libc_start_initAtom pl ∗
        (GotSlotFrozen pl (.sym "__init_array_start" true) ∗
         GotSlotFrozen pl (.sym "__init_array_end" true)) :=
      Entails.trans (Entails.of_eq (pers_dup ctx))
        (sepConj_mono hcode_self
          (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono hgot_start hgot_end)))
    exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx h1)
  have hProlog := startup_prolog5_reaches_v4 (onExit := onExit) libc_start_initAtom pl
    (.sym "__init_array_start" true) (.sym "__init_array_end" true)
    rb (32 + max 16 sNeed) hsp (by omega)
    (hAdrp1 := libc_start_init_adrp1_ok) (hAdrp2 := libc_start_init_adrp2_ok)
  refine Reaches.mono_pre
    (P' := ((CodeAtomLoaded libc_start_initAtom pl ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true)) ∗
        regsOwn rb ∗ StackBelow rb.sp (32 + max 16 sNeed)) ∗ (ctx ∗ P0))
    (by refine Entails.trans (sepConj_mono_left _ hctx_got) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hProlog) fun pc1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc1 = pl.atomAddr libc_start_initAtom.id + 0x14#64 ∧ 32 ≤ rb.sp.toNat⌝ ∗
      ((∃ₛ rb1 : MachineRegs,
        ⌜StartupSavedMid rb rb1 ∧
         rb1.x19 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__init_array_start" true)) ∧
         rb1.x20 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__init_array_end" true))⌝ ∗
        regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗
        StartupSpillSlots rb) ∗ (ctx ∗ P0)))
    (by sep_perm) (Reaches.pure_left fun ⟨hPc1, hSp32⟩ => ?_)
  subst hPc1
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb1 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb1 ∧
            rb1.x19 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__init_array_start" true)) ∧
            rb1.x20 = Arm64.Obj.pageOf (pl.gotSlot (.sym "__init_array_end" true))⌝ ∗
      (ctx ∗ regsOwn rb1 ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗
        initFiniNoopSpec.pre { rb1 with x30 := (pl.atomAddr libc_start_initAtom.id + 0x14#64) + 4#64 } ∗
        (StartupSpillSlots rb ∗ P0)))
    (by dsimp only [initFiniNoopSpec]; sep_perm)
    (Reaches.pure_left fun ⟨hMid1, hX19_1, hX20_1⟩ => ?_)
  rw [← hMid1.1]
  have hInitOk : AbiCallOk onExit (pl.symAddr "_init") ctx initFiniNoopSpec :=
    (init_sym_ok hinit hfall_init).mono_ctx hcrt_init
  refine v4_call26_step (atom := libc_start_initAtom) (off := 0x14)
    (r := { offset := 0x14, kind := .call26, target := .sym "_init" true, addend := 0 })
    hcode_self (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simpa [LinkPlacement.isUndefWeakTarget] using hndef_init) hven_init
    (by decide) (hMid1.sp_mod16 hsp) (by dsimp only [initFiniNoopSpec]; omega)
    (by simpa [LinkPlacement.targetBase] using hInitOk) fun rb2 hCs2 => ?_
  have hMid2 := hMid1.trans_cs hCs2
  rw [hMid2.1]
  have hGotPair := startup_got_pair_ldr_reaches_v4 (onExit := onExit) libc_start_initAtom pl
    (.sym "__init_array_start" true) (.sym "__init_array_end" true) 0x18 rb rb2 hMid2
    (by rw [hCs2.x19_eq, hX19_1]) (by rw [hCs2.x20_eq, hX20_1])
    (hLdr1 := libc_start_init_ldr1_ok) (hLdr2 := libc_start_init_ldr2_ok)
  refine Reaches.mono_pre
    (P' := ((CodeAtomLoaded libc_start_initAtom pl ∗
        GotSlotFrozen pl (.sym "__init_array_start" true) ∗
        GotSlotFrozen pl (.sym "__init_array_end" true)) ∗ regsOwn rb2) ∗
      (ctx ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗ P0 ∗ StartupSpillSlots rb))
    (by dsimp only [initFiniNoopSpec]; refine Entails.trans (sepConj_mono_left _ hctx_got) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hGotPair) fun pc3 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc3 = pl.atomAddr libc_start_initAtom.id + 0x20#64⌝ ∗
      ((∃ₛ rb3 : MachineRegs,
        ⌜StartupSavedMid rb rb3 ∧
         rb3.x19 = pl.targetBase (.sym "__init_array_start" true) ∧
         rb3.x20 = pl.targetBase (.sym "__init_array_end" true)⌝ ∗
        regsOwn rb3) ∗
       (ctx ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗ P0 ∗ StartupSpillSlots rb)))
    (by sep_perm) (Reaches.pure_left fun hPc3 => ?_)
  subst hPc3
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb3 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb3 ∧
            rb3.x19 = pl.targetBase (.sym "__init_array_start" true) ∧
            rb3.x20 = pl.targetBase (.sym "__init_array_end" true)⌝ ∗
      (ctx ∗ regsOwn rb3 ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗
        P0 ∗ StartupSpillSlots rb))
    (by sep_perm) (Reaches.pure_left fun ⟨hMid3, hX19_3, hX20_3⟩ => ?_)
  exact hcont hSp32 rb3 hMid3
    (by simpa [LinkPlacement.targetBase, harr_start] using hX19_3)
    (by simpa [LinkPlacement.targetBase, harr_end] using hX20_3)

private theorem libc_start_init_teardown_v4 {onExit : ProcessOutcome → Prop}
    {ctx P3 : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement} {sNeed : Nat} {rb rb6 : MachineRegs}
    (hcode_self : ctx ⊢ CodeAtomLoaded libc_start_initAtom pl)
    (hsp : rb.sp.toNat % 16 = 0) (hSp32 : 32 ≤ rb.sp.toNat)
    (hMid6 : StartupSavedMid rb rb6) (hDone : rb6.x19 = rb6.x20) :
    Reaches onExit (pl.atomAddr libc_start_initAtom.id + 0x20#64)
      (ctx ∗ regsOwn rb6 ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗
        P3 ∗ StartupSpillSlots rb)
      (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb',
        ⌜CalleeSavedPreservedFor .sysv rb rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb.sp (32 + max 16 sNeed) ∗ P3) := by
  have hCmpExit := startup_cmp_exit_reaches_v4 (onExit := onExit) libc_start_initAtom pl 0x20 false
    rb rb6 hMid6 hDone
  have hCtxCode : ctx ⊢ ctx ∗ CodeAtomLoaded libc_start_initAtom pl :=
    Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx hcode_self)
  refine Reaches.mono_pre
    (P' := (CodeAtomLoaded libc_start_initAtom pl ∗ regsOwn rb6) ∗
      (ctx ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗ StartupSpillSlots rb ∗ P3))
    (by refine Entails.trans (sepConj_mono_left _ hCtxCode) ?_; sep_perm) ?_
  refine Reaches.bind (Reaches.frame _ hCmpExit) fun pc7 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc7 = pl.atomAddr libc_start_initAtom.id + 0x34#64⌝ ∗
      ((∃ₛ rb7 : MachineRegs, ⌜StartupSavedMid rb rb7⌝ ∗ regsOwn rb7) ∗
       (ctx ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗ StartupSpillSlots rb ∗ P3)))
    (by sep_perm) (Reaches.pure_left fun hPc7 => ?_)
  subst hPc7
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb7 => ?_
  refine Reaches.mono_pre
    (P' := ⌜StartupSavedMid rb rb7⌝ ∗
      ((CodeAtomLoaded libc_start_initAtom pl ∗ regsOwn rb7 ∗
        StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗ StartupSpillSlots rb) ∗
       (ctx ∗ P3)))
    (by
      refine Entails.trans
        (Q := ⌜StartupSavedMid rb rb7⌝ ∗
          (ctx ∗ regsOwn rb7 ∗ StackBelow (rb.sp - 32#64) (32 + max 16 sNeed - 32) ∗
            StartupSpillSlots rb ∗ P3))
        (by sep_perm) ?_
      refine sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hCtxCode) ?_)
      sep_perm)
    (Reaches.pure_left fun hMid7 => ?_)
  have hEpilog := startup_ldp_epilog_reaches_v4 (onExit := onExit) libc_start_initAtom pl 0x34
    rb rb7 (32 + max 16 sNeed) hMid7 hsp hSp32 (by omega)
  refine Reaches.bind (Reaches.frame _ hEpilog) fun pc8 => ?_
  refine Reaches.mono_pre
    (P' := ⌜pc8 = pl.atomAddr libc_start_initAtom.id + 0x3c#64⌝ ∗
      ((∃ₛ rb8 : MachineRegs, ⌜CalleeSavedPreserved rb rb8 ∧ rb8.x30 = rb.x30⌝ ∗
        regsOwn rb8 ∗ StackBelow rb.sp (32 + max 16 sNeed)) ∗ (ctx ∗ P3)))
    (by sep_perm) (Reaches.pure_left fun hPc8 => ?_)
  subst hPc8
  simp only [sepExists_sepConj_left]
  refine Reaches.exists_left fun rb8 => ?_
  refine Reaches.mono_pre
    (P' := ⌜CalleeSavedPreserved rb rb8 ∧ rb8.x30 = rb.x30⌝ ∗
      ((CodeAtomLoaded libc_start_initAtom pl ∗ regsOwn rb8) ∗
       (StackBelow rb.sp (32 + max 16 sNeed) ∗ P3)))
    (by
      refine Entails.trans
        (Q := ⌜CalleeSavedPreserved rb rb8 ∧ rb8.x30 = rb.x30⌝ ∗
          (ctx ∗ regsOwn rb8 ∗ StackBelow rb.sp (32 + max 16 sNeed) ∗ P3))
        (by sep_perm) ?_
      refine sepConj_mono_right _ (Entails.trans (sepConj_mono_left _ hcode_self) ?_)
      sep_perm)
    (Reaches.pure_left fun ⟨hCs8, hX30_8⟩ => ?_)
  have hRet := libc_start_init_ret_reaches_v4 (onExit := onExit) pl rb8
  refine Reaches.mono_post (fun pc9 => ?_) (Reaches.frame _ hRet)
  rw [hX30_8]
  refine Entails.trans
    (Q := ⌜pc9 = rb.x30⌝ ∗ (regsOwn rb8 ∗ StackBelow rb.sp (32 + max 16 sNeed) ∗ P3))
    (by sep_perm) ?_
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (sepExists_intro _ rb8)
  exact pure_sepConj_intro_left hCs8 (Entails.refl _)

/-- `libc_start_initAtom` runs `_init` and the 3-entry `.init_array` (`fn0`, `fn1`, `fn2`),
    transitioning `P0 → P1 → P2 → P3`. -/
theorem libc_start_init_atom_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {initArrStart fn0 fn1 fn2 : BitVec 64}
    {sNeed : Nat}
    {spec0 spec1 spec2 : AbiSpec}
    {P0 P1 P2 P3 R0 R1 R2 : SepProp}
    (hctx : ctx ⊢ libcStartInitRustCtx pl initArrStart fn0 fn1 fn2)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none)
    (harr_start : pl.symAddr "__init_array_start" = initArrStart)
    (harr_end : pl.symAddr "__init_array_end" = initArrStart + 24#64)
    (harr_bound : initArrStart.toNat + 24 < 2 ^ 64)
    (hs0 : spec0.stackNeed ≤ sNeed)
    (hs1 : spec1.stackNeed ≤ sNeed)
    (hs2 : spec2.stackNeed ≤ sNeed)
    (hx30_0 : spec0.FrameX30)
    (hx30_1 : spec1.FrameX30)
    (hx30_2 : spec2.FrameX30)
    (hfn0 : AbiCallOk onExit fn0 ctx spec0)
    (hfn1 : AbiCallOk onExit fn1 ctx spec1)
    (hfn2 : AbiCallOk onExit fn2 ctx spec2)
    (hpre0 : ∀ rb, P0 ⊢ spec0.pre rb ∗ R0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec0.post rb rb' ∗ R0) ⊢ P1)
    (hpre1 : ∀ rb, P1 ⊢ spec1.pre rb ∗ R1)
    (hpost1 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec1.post rb rb' ∗ R1) ⊢ P2)
    (hpre2 : ∀ rb, P2 ⊢ spec2.pre rb ∗ R2)
    (hpost2 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec2.post rb rb' ∗ R2) ⊢ P3) :
    AbiCallOk onExit (pl.atomAddr libc_start_initAtom.id)
      ctx (libcStartInitRustSpec sNeed P0 P3) := by
  apply AbiCallOk.of_exact_stack
  intro rb hsp
  dsimp only [libcStartInitRustSpec]
  have hcode_self : ctx ⊢ CodeAtomLoaded libc_start_initAtom pl :=
    Entails.trans hctx (sepConj_elim_left _ _)
  have hcrt_init : ctx ⊢ crtInitCtx pl :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hgot_start : ctx ⊢ GotSlotFrozen pl (.sym "__init_array_start" true) :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)))
  have hgot_end : ctx ⊢ GotSlotFrozen pl (.sym "__init_array_end" true) :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))
  have harr_all : ctx ⊢
      ptsToU64 initArrStart .discarded fn0 ∗
      ptsToU64 (initArrStart + 8#64) .discarded fn1 ∗
      ptsToU64 (initArrStart + 16#64) .discarded fn2 :=
    Entails.trans hctx (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _)
          (Entails.trans (sepConj_elim_right _ _) (init_arr_split3 initArrStart fn0 fn1 fn2)))))
  have hslot0 : ctx ⊢ ptsToU64 initArrStart .discarded fn0 :=
    Entails.trans harr_all (sepConj_elim_left _ _)
  have hslot1 : ctx ⊢ ptsToU64 (initArrStart + 8#64) .discarded fn1 :=
    Entails.trans harr_all (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))
  have hslot2 : ctx ⊢ ptsToU64 (initArrStart + 16#64) .discarded fn2 :=
    Entails.trans harr_all (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_right _ _))
  have hLt0 : ¬ (initArrStart + 24#64 ≤ initArrStart) := by
    have h := init_arr_lt_end harr_bound (off := 0) (by decide)
    simpa [BitVec.add_zero] using h
  have hLt1 : ¬ (initArrStart + 24#64 ≤ initArrStart + 8#64) :=
    init_arr_lt_end harr_bound (off := 8) (by decide)
  have hLt2 : ¬ (initArrStart + 24#64 ≤ initArrStart + 16#64) :=
    init_arr_lt_end harr_bound (off := 16) (by decide)
  refine libc_start_init_setup_v4 hcode_self hcrt_init hgot_start hgot_end hinit hfall_init
    hndef_init hven_init harr_start harr_end hsp fun hSp32 rb3 hMid3 hX19_3 hX20_3 => ?_
  refine init_loop_iter_v4 hcode_self hslot0 hsp hMid3 hX19_3 hX20_3 hLt0 (by omega) hx30_0
    hfn0 hpre0 hpost0 fun rb4 hMid4 hX19_4 hX20_4 => ?_
  refine init_loop_iter_v4 hcode_self hslot1 hsp hMid4 hX19_4 hX20_4 hLt1 (by omega) hx30_1
    hfn1 hpre1 hpost1 fun rb5 hMid5 hX19_5 hX20_5 => ?_
  have h16 : (initArrStart + 8#64) + 8#64 = initArrStart + 16#64 := by bv_omega
  rw [h16] at hX19_5
  refine init_loop_iter_v4 hcode_self hslot2 hsp hMid5 hX19_5 hX20_5 hLt2 (by omega) hx30_2
    hfn2 hpre2 hpost2 fun rb6 hMid6 hX19_6 hX20_6 => ?_
  have h24 : (initArrStart + 16#64) + 8#64 = initArrStart + 24#64 := by bv_omega
  have hDone : rb6.x19 = rb6.x20 := by rw [hX19_6, h24, hX20_6]
  exact libc_start_init_teardown_v4 hcode_self hsp hSp32 hMid6 hDone

@[fn_spec "__libc_start_init"]
theorem libc_start_init_sym_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {initArrStart fn0 fn1 fn2 : BitVec 64}
    {sNeed : Nat}
    {spec0 spec1 spec2 : AbiSpec}
    {P0 P1 P2 P3 R0 R1 R2 : SepProp}
    (hsym : pl.symAddr "__libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hctx : ctx ⊢ libcStartInitRustCtx pl initArrStart fn0 fn1 fn2)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none)
    (harr_start : pl.symAddr "__init_array_start" = initArrStart)
    (harr_end : pl.symAddr "__init_array_end" = initArrStart + 24#64)
    (harr_bound : initArrStart.toNat + 24 < 2 ^ 64)
    (hs0 : spec0.stackNeed ≤ sNeed)
    (hs1 : spec1.stackNeed ≤ sNeed)
    (hs2 : spec2.stackNeed ≤ sNeed)
    (hx30_0 : spec0.FrameX30)
    (hx30_1 : spec1.FrameX30)
    (hx30_2 : spec2.FrameX30)
    (hfn0 : AbiCallOk onExit fn0 ctx spec0)
    (hfn1 : AbiCallOk onExit fn1 ctx spec1)
    (hfn2 : AbiCallOk onExit fn2 ctx spec2)
    (hpre0 : ∀ rb, P0 ⊢ spec0.pre rb ∗ R0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec0.post rb rb' ∗ R0) ⊢ P1)
    (hpre1 : ∀ rb, P1 ⊢ spec1.pre rb ∗ R1)
    (hpost1 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec1.post rb rb' ∗ R1) ⊢ P2)
    (hpre2 : ∀ rb, P2 ⊢ spec2.pre rb ∗ R2)
    (hpost2 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec2.post rb rb' ∗ R2) ⊢ P3) :
    AbiCallOk onExit (pl.symAddr "__libc_start_init")
      ctx (libcStartInitRustSpec sNeed P0 P3) := by
  rw [hsym]
  exact libc_start_init_atom_ok hctx hinit hfall_init hndef_init hven_init
    harr_start harr_end harr_bound hs0 hs1 hs2 hx30_0 hx30_1 hx30_2
    hfn0 hfn1 hfn2 hpre0 hpost0 hpre1 hpost1 hpre2 hpost2

@[fn_spec "libc_start_init"]
theorem libc_start_init_alias_ok {onExit : ProcessOutcome → Prop}
    {ctx : SepProp} [SepPersistent ctx]
    {pl : LinkPlacement}
    {initArrStart fn0 fn1 fn2 : BitVec 64}
    {sNeed : Nat}
    {spec0 spec1 spec2 : AbiSpec}
    {P0 P1 P2 P3 R0 R1 R2 : SepProp}
    (hsym : pl.symAddr "libc_start_init" = pl.atomAddr libc_start_initAtom.id)
    (hctx : ctx ⊢ libcStartInitRustCtx pl initArrStart fn0 fn1 fn2)
    (hinit : pl.symAddr "_init" = pl.atomAddr initAtom.id)
    (hfall_init : pl.atomAddr crtn_init_s3Atom.id = pl.atomAddr initAtom.id + 8#64)
    (hndef_init : pl.undefWeak "_init" = false)
    (hven_init : pl.veneerAt libc_start_initAtom.id 0x14 = none)
    (harr_start : pl.symAddr "__init_array_start" = initArrStart)
    (harr_end : pl.symAddr "__init_array_end" = initArrStart + 24#64)
    (harr_bound : initArrStart.toNat + 24 < 2 ^ 64)
    (hs0 : spec0.stackNeed ≤ sNeed)
    (hs1 : spec1.stackNeed ≤ sNeed)
    (hs2 : spec2.stackNeed ≤ sNeed)
    (hx30_0 : spec0.FrameX30)
    (hx30_1 : spec1.FrameX30)
    (hx30_2 : spec2.FrameX30)
    (hfn0 : AbiCallOk onExit fn0 ctx spec0)
    (hfn1 : AbiCallOk onExit fn1 ctx spec1)
    (hfn2 : AbiCallOk onExit fn2 ctx spec2)
    (hpre0 : ∀ rb, P0 ⊢ spec0.pre rb ∗ R0)
    (hpost0 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec0.post rb rb' ∗ R0) ⊢ P1)
    (hpre1 : ∀ rb, P1 ⊢ spec1.pre rb ∗ R1)
    (hpost1 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec1.post rb rb' ∗ R1) ⊢ P2)
    (hpre2 : ∀ rb, P2 ⊢ spec2.pre rb ∗ R2)
    (hpost2 : ∀ rb rb', CalleeSavedPreserved rb rb' → (spec2.post rb rb' ∗ R2) ⊢ P3) :
    AbiCallOk onExit (pl.symAddr "libc_start_init")
      ctx (libcStartInitRustSpec sNeed P0 P3) := by
  rw [hsym]
  exact libc_start_init_atom_ok hctx hinit hfall_init hndef_init hven_init
    harr_start harr_end harr_bound hs0 hs1 hs2 hx30_0 hx30_1 hx30_2
    hfn0 hfn1 hfn2 hpre0 hpost0 hpre1 hpost1 hpre2 hpost2

end VerifiedLibraries.MuslRust

end
