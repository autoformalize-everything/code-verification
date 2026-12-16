/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Fs.FileOps
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `std::fs::File::metadata` (`VerifiedLibraries.RustStd.Proofs.Fs.Metadata`)

Placement-generic `AtomSep` specification for `std::fs::File::metadata`, covering both
the `Ok(Metadata)` path (verbatim 128-byte `struct stat` copy-out via SIMD loads/stores) and the
`Err(Os(errno))` path (including optional `OS_FUNCTIONS` lazy initialization).
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## Atom Aliases & Private Helpers -/

public abbrev fileMetadataAtom : CodeAtom :=
  rNvMs2_NtCsiKaSbYLw9fL_3std2fsNtB5_4File8metadataAtom

public abbrev osFnTable71MetaAtomId : AtomId :=
  std_fs_env_io_lanon_1699e6c0cf99637dfdb5a66151c647f0_71AtomId

private theorem uninit_of_ptsTo_meta {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem ctx_dup_os_fn_got_meta {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false)) :
    ctx ⊢ ctx ∗
      ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
        .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") := by
  refine Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl (Entails.trans hgot ?_))
  unfold GotSlotFrozen
  have heq : Arm64.Obj.bytesLE 8
      (pl.targetBase (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false)) =
      leBytes64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") := by
    simp only [LinkPlacement.targetBase]
    generalize pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" = v
    simp only [Arm64.Obj.bytesLE, leBytes64]
    congr 1 <;> bv_solve
  rw [heq]; exact Entails.rfl

private theorem list_take_drop_split128 (bs : List (BitVec 8)) :
    bs = bs.take 8 ++
      (bs.drop 8).take 16 ++ (bs.drop 24).take 16 ++
      (bs.drop 40).take 16 ++ (bs.drop 56).take 16 ++
      (bs.drop 72).take 16 ++ (bs.drop 88).take 16 ++
      (bs.drop 104).take 16 ++ bs.drop 120 := by
  have step (k n : Nat) : bs.drop k = (bs.drop k).take n ++ bs.drop (k + n) := by
    have h := (List.take_append_drop n (bs.drop k)).symm
    rwa [List.drop_drop] at h
  have h1 : bs = bs.take 8 ++ bs.drop 8 := (List.take_append_drop 8 bs).symm
  have h2 := step 8 16
  have h3 := step 24 16
  have h4 := step 40 16
  have h5 := step 56 16
  have h6 := step 72 16
  have h7 := step 88 16
  have h8 := step 104 16
  conv => lhs; rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [List.append_assoc]

private theorem ptsTo_stat128_split (base : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length = 128) :
    ptsTo base .full bs =
      ptsTo base .full (bs.take 8) ∗
      ptsTo (base + 8#64) .full ((bs.drop 8).take 16) ∗
      ptsTo (base + 24#64) .full ((bs.drop 24).take 16) ∗
      ptsTo (base + 40#64) .full ((bs.drop 40).take 16) ∗
      ptsTo (base + 56#64) .full ((bs.drop 56).take 16) ∗
      ptsTo (base + 72#64) .full ((bs.drop 72).take 16) ∗
      ptsTo (base + 88#64) .full ((bs.drop 88).take 16) ∗
      ptsTo (base + 104#64) .full ((bs.drop 104).take 16) ∗
      ptsTo (base + 120#64) .full (bs.drop 120) := by
  have hsplit := list_take_drop_split128 bs
  conv => lhs; rw [hsplit]
  simp only [List.append_assoc]
  rw [ptsTo_append (by simp; omega)]
  rw [ptsTo_append (by simp; omega)]
  rw [ptsTo_append (by simp; omega)]
  rw [ptsTo_append (by simp; omega)]
  rw [ptsTo_append (by simp; omega)]
  rw [ptsTo_append (by simp; omega)]
  rw [ptsTo_append (by simp; omega)]
  rw [ptsTo_append (by simp; omega)]
  simp only [List.length_take, List.length_drop, hlen,
    show min 8 128 = 8 by decide, show min 16 (128 - 8) = 16 by decide,
    show min 16 (128 - 24) = 16 by decide, show min 16 (128 - 40) = 16 by decide,
    show min 16 (128 - 56) = 16 by decide, show min 16 (128 - 72) = 16 by decide,
    show min 16 (128 - 88) = 16 by decide, show min 16 (128 - 104) = 16 by decide]
  have ha24 : base + 8#64 + 16#64 = base + 24#64 := by bv_omega
  have ha40 : base + 24#64 + 16#64 = base + 40#64 := by bv_omega
  have ha56 : base + 40#64 + 16#64 = base + 56#64 := by bv_omega
  have ha72 : base + 56#64 + 16#64 = base + 72#64 := by bv_omega
  have ha88 : base + 72#64 + 16#64 = base + 88#64 := by bv_omega
  have ha104 : base + 88#64 + 16#64 = base + 104#64 := by bv_omega
  have ha120 : base + 104#64 + 16#64 = base + 120#64 := by bv_omega
  rw [ha24, ha40, ha56, ha72, ha88, ha104, ha120]

private theorem ptsToUninit_136_split (p : BitVec 64) :
    ptsToUninit p 136 =
      ptsToUninit p 16 ∗
      ptsToUninit (p + 16#64) 32 ∗
      ptsToUninit (p + 48#64) 32 ∗
      ptsToUninit (p + 80#64) 32 ∗
      ptsToUninit (p + 112#64) 16 ∗
      ptsToUninit (p + 128#64) 8 := by
  have h1 := ptsToUninit_split p 16 120 (by omega)
  have h2 := ptsToUninit_split (p + 16#64) 32 88 (by omega)
  have h3 := ptsToUninit_split (p + 48#64) 32 56 (by omega)
  have h4 := ptsToUninit_split (p + 80#64) 32 24 (by omega)
  have h5 := ptsToUninit_split (p + 112#64) 16 8 (by omega)
  have ha48 : p + 16#64 + 32#64 = p + 48#64 := by bv_omega
  have ha80 : p + 48#64 + 32#64 = p + 80#64 := by bv_omega
  have ha112 : p + 80#64 + 32#64 = p + 112#64 := by bv_omega
  have ha128 : p + 112#64 + 16#64 = p + 128#64 := by bv_omega
  rw [ha48] at h2; rw [ha80] at h3; rw [ha112] at h4; rw [ha128] at h5
  rw [h1, h2, h3, h4, h5]

private theorem ptsToUninit_128_quad32 (p : BitVec 64) :
    ptsToUninit p 128 =
      ptsToUninit p 32 ∗
      ptsToUninit (p + 32#64) 32 ∗
      ptsToUninit (p + 64#64) 32 ∗
      ptsToUninit (p + 96#64) 32 := by
  have h1 := ptsToUninit_split p 32 96 (by omega)
  have h2 := ptsToUninit_split (p + 32#64) 32 64 (by omega)
  have h3 := ptsToUninit_split (p + 64#64) 32 32 (by omega)
  have ha64 : p + 32#64 + 32#64 = p + 64#64 := by bv_omega
  have ha96 : p + 64#64 + 32#64 = p + 96#64 := by bv_omega
  rw [ha64] at h2; rw [ha96] at h3
  rw [h1, h2, h3]

public section

abbrev stdFileMetadataSym : String :=
  "_RNvMs2_NtCsiKaSbYLw9fL_3std2fsNtB5_4File8metadata"

@[expose] def stdFileMetadataCode (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded fileMetadataAtom pl

instance stdFileMetadataCode_persistent (pl : LinkPlacement) :
    SepPersistent (stdFileMetadataCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded fileMetadataAtom pl))

@[expose] def stdFileMetadataPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr stdFileMetadataSym = pl.atomAddr fileMetadataAtom.id ∧
  pl.veneerAt fileMetadataAtom.id 0x30 = none ∧
  pl.veneerAt fileMetadataAtom.id 0x88 = none ∧
  pl.veneerAt fileMetadataAtom.id 0xd4 = none

/-- Address of the `std::io::error::os_functions` vtable used by `File::metadata`. -/
@[expose] def osFnTableMetaAddr (pl : LinkPlacement) : BitVec 64 := pl.atomAddr osFnTable71MetaAtomId

/-- Rust `io::Result<Metadata>` (`136 B` sret layout) written to `outPtr`:
    - `Ok(statBytes)` (`ret32 ≠ -1`): `[outPtr] = 0#64`, `[outPtr + 8..136) = statBytes`
    - `Err(rawOsError err32)` (`ret32 = -1`): `[outPtr] = 1#64`, `[outPtr + 8] = packRawOsError err32`,
      `[outPtr + 16..136)` uninit. -/
@[expose] def IoResultMetadataOut (outPtr : BitVec 64)
    (ret32 err32 : BitVec 32) (statBytes : List (BitVec 8)) : SepProp :=
  if ret32 == -1#32 then
    ptsToU64 outPtr .full 1#64 ∗
    ptsToU64 (outPtr + 8#64) .full (packRawOsError err32) ∗
    ptsToUninit (outPtr + 16#64) 120
  else
    ptsToU64 outPtr .full 0#64 ∗
    ptsTo (outPtr + 8#64) .full statBytes

/-- Contract for `std::fs::File::metadata(self = fdPtr, sret = outPtr)` covering both
    `Ok(Metadata)` (`ret32 ≠ -1`) and `Err(Os(errno))` (`ret32 = -1`). -/
@[expose] def stdFileMetadataSpec (innerStack : Nat) (pl : LinkPlacement)
    (fdPtr outPtr : BitVec 64) (dqFd : Dfrac) (fd32 : BitVec 32)
    (tp : BitVec 64) (ret32 err32 : BitVec 32) (statBytes : List (BitVec 8))
    (preSys postSys : SepProp) : AbiSpec where
  stackNeed := 160 + innerStack
  pre := fun rb =>
    ⌜rb.x0 = fdPtr ∧ rb.x8 = outPtr ∧ statBytes.length = 128⌝ ∗
    ptsToU32 fdPtr dqFd fd32 ∗
    ptsToUninit outPtr 136 ∗
    (∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 ∗
    preSys
  post := fun _ _ =>
    ptsToU32 fdPtr dqFd fd32 ∗
    IoResultMetadataOut outPtr ret32 err32 statBytes ∗
    (∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 ∗
    postSys

#derive_abi_frames stdFileMetadataSpec

@[fn_spec "_RNvMs2_NtCsiKaSbYLw9fL_3std2fsNtB5_4File8metadata"]
theorem std_file_metadata_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (innerStack : Nat) (fdPtr outPtr : BitVec 64) (dqFd : Dfrac) (fd32 : BitVec 32)
    (tp : BitVec 64) (ret32 err32 : BitVec 32) (statBytes : List (BitVec 8))
    (preSys postSys : SepProp)
    (hpl : stdFileMetadataPlacementOk pl)
    (hcode : ctx ⊢ stdFileMetadataCode pl)
    (hgot : ctx ⊢ GotSlotFrozen pl (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
    (hfstat : ∀ statBuf : BitVec 64,
      AbiCallOk onExit (pl.symAddr "fstat") ctx
        { stackNeed := innerStack
          pre := fun rb =>
            ⌜rb.x0.truncate 32 = fd32 ∧ rb.x1 = statBuf⌝ ∗
            ptsToUninit statBuf 128 ∗ preSys
          post := fun _ rb' =>
            ⌜rb'.x0.truncate 32 = ret32⌝ ∗
            (if ret32 == -1#32 then ptsToUninit statBuf 128 else ptsTo statBuf .full statBytes) ∗
            postSys })
    (herrno : AbiCallOk onExit (pl.symAddr "__errno_location") ctx (errnoLocationSpec tp))
    (hsetfn : ∀ curFn : BitVec 64, AbiCallOk onExit
      (pl.symAddr "_RNvNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions13set_functions19set_functions_inner") ctx
      { stackNeed := innerStack
        pre := fun rb =>
          ⌜rb.x0 = osFnTableMetaAddr pl⌝ ∗
          ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn
        post := fun _ _ =>
          ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS")
            .full (osFnTableMetaAddr pl) }) :
    AbiCallOk onExit (pl.symAddr stdFileMetadataSym) ctx
      (stdFileMetadataSpec innerStack pl fdPtr outPtr dqFd fd32 tp ret32 err32 statBytes preSys postSys) := by
  obtain ⟨hsym, hven30, hven88, hvend4⟩ := hpl
  unfold stdFileMetadataCode at hcode; rw [hsym]
  unfold osFnTableMetaAddr at hsetfn
  have hcode_tp : ctx ∗ tpidrOwn .discarded tp ⊢ CodeAtomLoaded fileMetadataAtom pl :=
    Entails.trans (sepConj_elim_left _ _) hcode
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [stdFileMetadataSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = fdPtr ∧ rb0.x8 = outPtr ∧ statBytes.length = 128⌝ ∗
      ((∃ₛ curFn, ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn) ∗
        (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (160 + innerStack) ∗
          ptsToU32 fdPtr dqFd fd32 ∗ ptsToUninit outPtr 136 ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 ∗ preSys)))
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx8, hlen128⟩ => ?_)
  refine Reaches.mono_pre (Entails.of_eq (sepExists_sepConj_left _ _))
    (Reaches.exists_left fun curFn => ?_)
  rw [← hx0]
  sym_stack_alloc 160
  sym_steps 4
  refine Reaches.mono_pre
    (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (rb0.sp - 160#64) 128 ∗ _)
      (Entails.trans (sepConj_mono (Entails.of_eq (ptsToUninit_128_quad32 _)) Entails.rfl) (by sep_perm))) ?_
  sym_steps
  refine uninit_of_ptsTo_meta (addr := rb0.sp - 160#64) (bs := leBytes128 0#128 ++ leBytes128 0#128) (n := 32) (by sep_perm) (by decide) ?_
  refine uninit_of_ptsTo_meta (addr := rb0.sp - 160#64 + 32#64) (bs := leBytes128 0#128 ++ leBytes128 0#128) (n := 32) (by sep_perm) (by decide) ?_
  refine uninit_of_ptsTo_meta (addr := rb0.sp - 160#64 + 64#64) (bs := leBytes128 0#128 ++ leBytes128 0#128) (n := 32) (by sep_perm) (by decide) ?_
  refine uninit_of_ptsTo_meta (addr := rb0.sp - 160#64 + 96#64) (bs := leBytes128 0#128 ++ leBytes128 0#128) (n := 32) (by sep_perm) (by decide) ?_
  refine Reaches.mono_pre (P' := ptsToUninit (rb0.sp - 160#64) 128 ∗ _)
    (by rw [ptsToUninit_128_quad32]; sep_perm) ?_
  sym_call (hfstat (rb0.sp - 160#64))
  have hcs_fstat := hcs
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0.truncate 32 = ret32⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun hret0 => ?_)
  sym_steps 1
  sym_branch heq_m1
  · -- `ret32 = -1`: `Err(rawOsError err32)`
    have hret_eq : (ret32 == -1#32) = true := by
      rw [beq_iff_eq, ← hret0]; bv_solve
    have hret_eq' : (ret32 == 4294967295#32) = true := hret_eq
    simp only [hret_eq, hret_eq', ↓reduceIte, IoResultMetadataOut]
    sym_call (herrno)
    have hcs_errno := hcs
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun herr_ptr => ?_)
    rw [herr_ptr]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ctx ∗ _)
        (Entails.trans (sepConj_mono (ctx_dup_os_fn_got_meta hgot) Entails.rfl) (by sep_perm))) ?_
    sym_steps
    -- Common finish at `+0xac` once `OS_FUNCTIONS` is initialized
    have hpack : ∀ (rb_f : MachineRegs) (curFn' : BitVec 64),
        rb_f.x19 = outPtr → rb_f.x20 = BitVec.signExtend 64 err32 →
        rb_f.sp = rb0.sp - 160#64 →
        CalleeSavedPreservedFor .sysv
          { rb0 with x19 := rb_f.x19, x20 := rb_f.x20, x29 := rb_f.x29, x30 := rb_f.x30, sp := rb_f.sp } rb_f →
        Reaches onExit (pl.atomAddr fileMetadataAtom.id + 0xac#64)
          (ctx ∗ regsOwn rb_f ∗ StackBelow (rb0.sp - 160#64) (160 + innerStack - 160) ∗
            ptsToUninit (rb0.sp - 160#64) 128 ∗
            ptsTo (rb0.sp - 160#64 + 128#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 160#64 + 144#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19) ∗
            ptsToU32 rb0.x0 dqFd fd32 ∗
            ptsToUninit outPtr 136 ∗
            ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn' ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 ∗ postSys)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb',
            ⌜CalleeSavedPreservedFor .sysv rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (160 + innerStack) ∗
            ptsToU32 rb0.x0 dqFd fd32 ∗
            (ptsToU64 outPtr .full 1#64 ∗ ptsToU64 (outPtr + 8#64) .full (packRawOsError err32) ∗
              ptsToUninit (outPtr + 16#64) 120) ∗
            (∃ₛ fn', ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full fn') ∗
            tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full err32 ∗ postSys) := by
      intro rb_f curFn' hfx19 hfx20 hfsp hfcs
      have hrb_eq : rb_f = ({ rb_f with x19 := outPtr, x20 := BitVec.signExtend 64 err32, sp := rb0.sp - 160#64 } : MachineRegs) := by
        cases rb_f; simp_all
      conv => arg 3; rw [hrb_eq]
      have hsplit_out : ptsToUninit outPtr 136 = ptsToUninit outPtr 16 ∗ ptsToUninit (outPtr + 16#64) 120 :=
        ptsToUninit_split outPtr 16 120 (by omega)
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢ ptsToUninit outPtr 136 ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hsplit_out) Entails.rfl) (by sep_perm))) ?_
      sym_steps
      have hpair_err :
          ptsTo outPtr .full
            (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) ++
              leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) ||| BitVec.signExtend 64 err32 <<< 32)) =
          ptsToU64 outPtr .full 1#64 ∗ ptsToU64 (outPtr + 8#64) .full (packRawOsError err32) := by
        have h1 : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        have h2 : (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) ||| BitVec.signExtend 64 err32 <<< 32) =
            packRawOsError err32 := by
          unfold packRawOsError; bv_solve
        rw [h1, h2]
        have h := ptsTo_append (addr := outPtr) (dq := .full)
          (bs1 := leBytes64 1#64) (bs2 := leBytes64 (packRawOsError err32)) (by simp)
        simpa [ptsToU64] using h
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            ptsTo outPtr .full
              (leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)) ++
                leBytes64 (BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) ||| BitVec.signExtend 64 err32 <<< 32)) ∗ _)
          (Entails.trans (sepConj_mono (Entails.of_eq hpair_err) Entails.rfl) (by sep_perm))) ?_
      refine Reaches.mono_pre
        (Entails.trans (by sep_perm : _ ⊢
            ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn' ∗ _)
          (Entails.trans (sepConj_mono (sepExists_intro _ curFn') Entails.rfl) (by sep_perm))) ?_
      sym_stack_free
      sym_ret!
    sym_branch hne_fn
    · -- `curFn ≠ osFnTable71MetaAtomId`: call `set_functions_inner`
      sym_steps
      have hcode_got :
          ctx ∗
          ptsToU64 (pl.gotSlot (.sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS" false))
            .discarded (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") ∗
          ctx ∗ tpidrOwn .discarded tp ⊢ CodeAtomLoaded fileMetadataAtom pl :=
        Entails.trans (sepConj_elim_left _ _) hcode
      sym_call (hsetfn curFn)
      sym_steps 1
      let rb_f1 : MachineRegs :=
        { rb_ret with
          x19 := rb0.x8, x20 := BitVec.signExtend 64 err32,
          x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24,
          x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
          x29 := rb0.sp - 160#64 + 128#64, sp := rb0.sp - 160#64 }
      refine Reaches.mono_pre (by sep_perm)
        (hpack rb_f1 (pl.atomAddr osFnTable71MetaAtomId) hx8 rfl rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs.d8_eq.trans (hcs_errno.d8_eq.trans hcs_fstat.d8_eq),
            d9_eq := hcs.d9_eq.trans (hcs_errno.d9_eq.trans hcs_fstat.d9_eq),
            d10_eq := hcs.d10_eq.trans (hcs_errno.d10_eq.trans hcs_fstat.d10_eq),
            d11_eq := hcs.d11_eq.trans (hcs_errno.d11_eq.trans hcs_fstat.d11_eq),
            d12_eq := hcs.d12_eq.trans (hcs_errno.d12_eq.trans hcs_fstat.d12_eq),
            d13_eq := hcs.d13_eq.trans (hcs_errno.d13_eq.trans hcs_fstat.d13_eq),
            d14_eq := hcs.d14_eq.trans (hcs_errno.d14_eq.trans hcs_fstat.d14_eq),
            d15_eq := hcs.d15_eq.trans (hcs_errno.d15_eq.trans hcs_fstat.d15_eq) })
    · -- `curFn = osFnTable71MetaAtomId`: fast path straight to `+0xac`
      let rb_f2 : MachineRegs :=
        { rb_ret with
          x0 := tp - 164#64, x8 := curFn,
          x9 := pl.atomAddr osFnTable71MetaAtomId,
          x19 := rb0.x8, x20 := BitVec.signExtend 64 err32,
          x21 := rb0.x21, x22 := rb0.x22, x23 := rb0.x23, x24 := rb0.x24,
          x25 := rb0.x25, x26 := rb0.x26, x27 := rb0.x27, x28 := rb0.x28,
          x29 := rb0.sp - 160#64 + 128#64, sp := rb0.sp - 160#64,
          pstate := subPState curFn (pl.atomAddr osFnTable71MetaAtomId) }
      refine Reaches.mono_pre (by sep_perm)
        (hpack rb_f2 curFn hx8 rfl rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x27_eq := rfl, x28_eq := rfl,
            x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs_errno.d8_eq.trans hcs_fstat.d8_eq,
            d9_eq := hcs_errno.d9_eq.trans hcs_fstat.d9_eq,
            d10_eq := hcs_errno.d10_eq.trans hcs_fstat.d10_eq,
            d11_eq := hcs_errno.d11_eq.trans hcs_fstat.d11_eq,
            d12_eq := hcs_errno.d12_eq.trans hcs_fstat.d12_eq,
            d13_eq := hcs_errno.d13_eq.trans hcs_fstat.d13_eq,
            d14_eq := hcs_errno.d14_eq.trans hcs_fstat.d14_eq,
            d15_eq := hcs_errno.d15_eq.trans hcs_fstat.d15_eq })
  · -- `ret32 ≠ -1`: `Ok(statBytes)`
    have hret_ne : (ret32 == -1#32) = false := by
      rw [beq_eq_false_iff_ne]; intro heq; rw [hret0, heq] at heq_m1; simp at heq_m1
    have hret_ne' : (ret32 == 4294967295#32) = false := hret_ne
    simp only [hret_ne, hret_ne', ↓reduceIte, Bool.false_eq_true, IoResultMetadataOut]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (rb0.sp - 160#64) .full statBytes ∗ ptsToUninit outPtr 136 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq (ptsTo_stat128_split _ statBytes hlen128))
          (sepConj_mono (Entails.of_eq (ptsToUninit_136_split outPtr)) Entails.rfl)) (by sep_perm))) ?_
    rw [hx8]
    sym_steps
    -- Simplify `leBytes64 (word64OfBytesLE ...)` and `leBytes128 (word128OfBytesLE ...)` back to slices of `statBytes`
    have hw0 : leBytes64 (word64OfBytesLE (statBytes.take 8) 0) = statBytes.take 8 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes64_word64OfBytesLE (xs := statBytes.take 8) (off := 0) (by simp [hlen128])
    have hw1 : leBytes128 (word128OfBytesLE ((statBytes.drop 8).take 16) 0) = (statBytes.drop 8).take 16 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes128_word128OfBytesLE (xs := (statBytes.drop 8).take 16) (off := 0) (by simp [hlen128])
    have hw2 : leBytes128 (word128OfBytesLE ((statBytes.drop 24).take 16) 0) = (statBytes.drop 24).take 16 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes128_word128OfBytesLE (xs := (statBytes.drop 24).take 16) (off := 0) (by simp [hlen128])
    have hw3 : leBytes128 (word128OfBytesLE ((statBytes.drop 40).take 16) 0) = (statBytes.drop 40).take 16 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes128_word128OfBytesLE (xs := (statBytes.drop 40).take 16) (off := 0) (by simp [hlen128])
    have hw4 : leBytes128 (word128OfBytesLE ((statBytes.drop 56).take 16) 0) = (statBytes.drop 56).take 16 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes128_word128OfBytesLE (xs := (statBytes.drop 56).take 16) (off := 0) (by simp [hlen128])
    have hw5 : leBytes128 (word128OfBytesLE ((statBytes.drop 72).take 16) 0) = (statBytes.drop 72).take 16 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes128_word128OfBytesLE (xs := (statBytes.drop 72).take 16) (off := 0) (by simp [hlen128])
    have hw6 : leBytes128 (word128OfBytesLE ((statBytes.drop 88).take 16) 0) = (statBytes.drop 88).take 16 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes128_word128OfBytesLE (xs := (statBytes.drop 88).take 16) (off := 0) (by simp [hlen128])
    have hw7 : leBytes128 (word128OfBytesLE ((statBytes.drop 104).take 16) 0) = (statBytes.drop 104).take 16 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes128_word128OfBytesLE (xs := (statBytes.drop 104).take 16) (off := 0) (by simp [hlen128])
    have hw8 : leBytes64 (word64OfBytesLE (statBytes.drop 120) 0) = statBytes.drop 120 := by
      simpa [List.take_of_length_le, hlen128] using Pure.leBytes64_word64OfBytesLE (xs := statBytes.drop 120) (off := 0) (by simp [hlen128])
    rw [hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hw8]
    have hsplit_out0 : ptsTo outPtr .full (leBytes64 0#64 ++ statBytes.take 8) =
        ptsToU64 outPtr .full 0#64 ∗ ptsTo (outPtr + 8#64) .full (statBytes.take 8) := by
      have h := ptsTo_append (addr := outPtr) (dq := .full)
        (bs1 := leBytes64 0#64) (bs2 := statBytes.take 8) (by simp [hlen128])
      simpa [ptsToU64] using h
    have hsplit_out1 : ptsTo (outPtr + 16#64) .full ((statBytes.drop 8).take 16 ++ (statBytes.drop 24).take 16) =
        ptsTo (outPtr + 16#64) .full ((statBytes.drop 8).take 16) ∗
        ptsTo (outPtr + 32#64) .full ((statBytes.drop 24).take 16) := by
      have h := ptsTo_append (addr := outPtr + 16#64) (dq := .full)
        (bs1 := (statBytes.drop 8).take 16) (bs2 := (statBytes.drop 24).take 16) (by simp [hlen128])
      have ha : outPtr + 16#64 + 16#64 = outPtr + 32#64 := by bv_omega
      simpa [List.length_take, List.length_drop, hlen128, ha] using h
    have hsplit_out2 : ptsTo (outPtr + 48#64) .full ((statBytes.drop 40).take 16 ++ (statBytes.drop 56).take 16) =
        ptsTo (outPtr + 48#64) .full ((statBytes.drop 40).take 16) ∗
        ptsTo (outPtr + 64#64) .full ((statBytes.drop 56).take 16) := by
      have h := ptsTo_append (addr := outPtr + 48#64) (dq := .full)
        (bs1 := (statBytes.drop 40).take 16) (bs2 := (statBytes.drop 56).take 16) (by simp [hlen128])
      have ha : outPtr + 48#64 + 16#64 = outPtr + 64#64 := by bv_omega
      simpa [List.length_take, List.length_drop, hlen128, ha] using h
    have hsplit_out3 : ptsTo (outPtr + 80#64) .full ((statBytes.drop 72).take 16 ++ (statBytes.drop 88).take 16) =
        ptsTo (outPtr + 80#64) .full ((statBytes.drop 72).take 16) ∗
        ptsTo (outPtr + 96#64) .full ((statBytes.drop 88).take 16) := by
      have h := ptsTo_append (addr := outPtr + 80#64) (dq := .full)
        (bs1 := (statBytes.drop 72).take 16) (bs2 := (statBytes.drop 88).take 16) (by simp [hlen128])
      have ha : outPtr + 80#64 + 16#64 = outPtr + 96#64 := by bv_omega
      simpa [List.length_take, List.length_drop, hlen128, ha] using h
    have hout_reasm :
        ptsTo (outPtr + 8#64) .full (statBytes.take 8) ∗
        ptsTo (outPtr + 16#64) .full ((statBytes.drop 8).take 16) ∗
        ptsTo (outPtr + 32#64) .full ((statBytes.drop 24).take 16) ∗
        ptsTo (outPtr + 48#64) .full ((statBytes.drop 40).take 16) ∗
        ptsTo (outPtr + 64#64) .full ((statBytes.drop 56).take 16) ∗
        ptsTo (outPtr + 80#64) .full ((statBytes.drop 72).take 16) ∗
        ptsTo (outPtr + 96#64) .full ((statBytes.drop 88).take 16) ∗
        ptsTo (outPtr + 112#64) .full ((statBytes.drop 104).take 16) ∗
        ptsTo (outPtr + 128#64) .full (statBytes.drop 120) =
        ptsTo (outPtr + 8#64) .full statBytes := by
      have h := (ptsTo_stat128_split (outPtr + 8#64) statBytes hlen128).symm
      have ha16 : outPtr + 8#64 + 8#64 = outPtr + 16#64 := by bv_omega
      have ha32 : outPtr + 8#64 + 24#64 = outPtr + 32#64 := by bv_omega
      have ha48 : outPtr + 8#64 + 40#64 = outPtr + 48#64 := by bv_omega
      have ha64 : outPtr + 8#64 + 56#64 = outPtr + 64#64 := by bv_omega
      have ha80 : outPtr + 8#64 + 72#64 = outPtr + 80#64 := by bv_omega
      have ha96 : outPtr + 8#64 + 88#64 = outPtr + 96#64 := by bv_omega
      have ha112 : outPtr + 8#64 + 104#64 = outPtr + 112#64 := by bv_omega
      have ha128 : outPtr + 8#64 + 120#64 = outPtr + 128#64 := by bv_omega
      rw [ha16, ha32, ha48, ha64, ha80, ha96, ha112, ha128] at h
      exact h
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          ptsTo outPtr .full (leBytes64 0#64 ++ statBytes.take 8) ∗
          ptsTo (outPtr + 16#64) .full ((statBytes.drop 8).take 16 ++ (statBytes.drop 24).take 16) ∗
          ptsTo (outPtr + 48#64) .full ((statBytes.drop 40).take 16 ++ (statBytes.drop 56).take 16) ∗
          ptsTo (outPtr + 80#64) .full ((statBytes.drop 72).take 16 ++ (statBytes.drop 88).take 16) ∗ _)
        (Entails.trans
          (sepConj_mono (Entails.of_eq hsplit_out0)
            (sepConj_mono (Entails.of_eq hsplit_out1)
              (sepConj_mono (Entails.of_eq hsplit_out2)
                (sepConj_mono (Entails.of_eq hsplit_out3) Entails.rfl))))
          (by sep_perm))) ?_
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          (ptsTo (outPtr + 8#64) .full (statBytes.take 8) ∗
            ptsTo (outPtr + 16#64) .full ((statBytes.drop 8).take 16) ∗
            ptsTo (outPtr + 32#64) .full ((statBytes.drop 24).take 16) ∗
            ptsTo (outPtr + 48#64) .full ((statBytes.drop 40).take 16) ∗
            ptsTo (outPtr + 64#64) .full ((statBytes.drop 56).take 16) ∗
            ptsTo (outPtr + 80#64) .full ((statBytes.drop 72).take 16) ∗
            ptsTo (outPtr + 96#64) .full ((statBytes.drop 88).take 16) ∗
            ptsTo (outPtr + 112#64) .full ((statBytes.drop 104).take 16) ∗
            ptsTo (outPtr + 128#64) .full (statBytes.drop 120)) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hout_reasm) Entails.rfl) (by sep_perm))) ?_
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (pl.symAddr "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS") .full curFn ∗ _)
        (Entails.trans (sepConj_mono (sepExists_intro _ curFn) Entails.rfl) (by sep_perm))) ?_
    sym_stack_free
    sym_ret!

end

end VerifiedLibraries.RustStd
