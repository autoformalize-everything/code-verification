/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.HrmSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.StoresDrop -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunDefs -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.MainRunBundleLeaves

/-!
# Shared Frame Invariants, Terminal Return, & Base Unwind Epilogues (`Cli.MainRunEpilogue1`)

Defines callee-saved register/frame invariants, `RawHeapBuf` deallocation helpers, terminal return
(`+0x2c84`), tail-deallocation (`+0x0180`), and base error cleanup epilogues (`+0x2c7c`, `+0x2c74`,
`+0x2c54`, `+0x0ba8`, `+0x0b8c`) of `libsignal_cli::run` in
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainRunEpilogue1

open Arm64
open Arm64.Process (ProcessOutcome)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Dfrac Entails Reaches ReachesAt MachineRegs CalleeSavedPreserved
  regsOwn StackBelow stackBelow_free_uninit
  emp ptsTo ptsToU64 ptsToUninit ptsTo_nil ptsToUninit_add
  fdCredit fsEntries
  sepExists_intro sepConj_assoc sepConj_mono_left
  pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord RustBoxSliceOwn RustVecU8Own
)
open LibsignalBinary.Proofs.Cli.Coins (CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  DirEntrySliceOwn DirOwn StoresState StoresOwn CliRunResultOwn CliHwStorageInv
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (HrmEval cliRunAtom)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  CliStoresDropPlacement CliStoresDropLoadedCtx
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx reaches_bind_framed reaches_finish_tail_dealloc
  reaches_forget_ptsTo reaches_merge_uninit ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.StoresDrop (
  dropGlueStoresSpec_frameX16 dropGlueStoresSpec_frameX30
  cli_drop_glue_stores_atom_ok
)
open LibsignalBinary.Proofs.Cli.MainRunDefs (
  VecU8Tail rustVecU8Own_open_slice
)
open LibsignalBinary.Proofs.Cli.MainRunBundleLeaves (
  reaches_drop_ro reaches_mat_uninit
)
attribute [local irreducible] CliHwStorageInv

attribute [local simp]
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dropGlueStoresSpec_frameX16 dropGlueStoresSpec_frameX30

/-! ## 1. Callee-Saved Register & Frame Invariants -/

/-- Preservation of low 64-bit halves `d8..d15` (`v8.truncate 64 .. v15.truncate 64`). -/
abbrev RunSimdSaved (rb0 rb : MachineRegs) : Prop :=
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

theorem runSimdSaved_refl (rb0 : MachineRegs) : RunSimdSaved rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem runSimdSaved_of_cs {rb0 rb1 rb2 : MachineRegs}
    (h1 : RunSimdSaved rb0 rb1) (h2 : CalleeSavedPreserved rb1 rb2) :
    RunSimdSaved rb0 rb2 := by
  rcases h1 with ⟨v8, v9, v10, v11, v12, v13, v14, v15⟩
  exact ⟨h2.d8_eq.trans v8, h2.d9_eq.trans v9, h2.d10_eq.trans v10, h2.d11_eq.trans v11,
    h2.d12_eq.trans v12, h2.d13_eq.trans v13, h2.d14_eq.trans v14, h2.d15_eq.trans v15⟩

theorem runSimdSaved_step {rb0 rPre rb rb_ret rbA : MachineRegs}
    (h2 : CalleeSavedPreserved rPre rb_ret) (h1 : RunSimdSaved rb0 rb)
    (hpre : rPre.simd.v8 = rb.simd.v8 ∧ rPre.simd.v9 = rb.simd.v9 ∧
            rPre.simd.v10 = rb.simd.v10 ∧ rPre.simd.v11 = rb.simd.v11 ∧
            rPre.simd.v12 = rb.simd.v12 ∧ rPre.simd.v13 = rb.simd.v13 ∧
            rPre.simd.v14 = rb.simd.v14 ∧ rPre.simd.v15 = rb.simd.v15 := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (hret : rbA.simd.v8 = rb_ret.simd.v8 ∧ rbA.simd.v9 = rb_ret.simd.v9 ∧
            rbA.simd.v10 = rb_ret.simd.v10 ∧ rbA.simd.v11 = rb_ret.simd.v11 ∧
            rbA.simd.v12 = rb_ret.simd.v12 ∧ rbA.simd.v13 = rb_ret.simd.v13 ∧
            rbA.simd.v14 = rb_ret.simd.v14 ∧ rbA.simd.v15 = rb_ret.simd.v15 := by
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) :
    RunSimdSaved rb0 rbA := by
  rcases h1 with ⟨v8, v9, v10, v11, v12, v13, v14, v15⟩
  rcases hpre with ⟨p8, p9, p10, p11, p12, p13, p14, p15⟩
  rcases hret with ⟨q8, q9, q10, q11, q12, q13, q14, q15⟩
  exact ⟨by rw [q8, h2.d8_eq, p8, v8], by rw [q9, h2.d9_eq, p9, v9],
    by rw [q10, h2.d10_eq, p10, v10], by rw [q11, h2.d11_eq, p11, v11],
    by rw [q12, h2.d12_eq, p12, v12], by rw [q13, h2.d13_eq, p13, v13],
    by rw [q14, h2.d14_eq, p14, v14], by rw [q15, h2.d15_eq, p15, v15]⟩

theorem cs_of_runSimdSaved {rb0 rb : MachineRegs} (h : RunSimdSaved rb0 rb) :
    CalleeSavedPreserved
      { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                 x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                 x27 := rb.x27, x28 := rb.x28, x29 := rb.x29, sp := rb.sp } rb := by
  rcases h with ⟨v8, v9, v10, v11, v12, v13, v14, v15⟩
  exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
          x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
          d8_eq := v8, d9_eq := v9, d10_eq := v10, d11_eq := v11,
          d12_eq := v12, d13_eq := v13, d14_eq := v14, d15_eq := v15 }

/-- Saved `x19..x30` callee-saved register area (`96` B at `[spSaved, spSaved + 96)`). -/
@[expose] def RunSavedRegs (spSaved : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo spSaved .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spSaved + 16#64) .full (leBytes64 rb0.x28 ++ leBytes64 rb0.x27) ∗
  ptsTo (spSaved + 32#64) .full (leBytes64 rb0.x26 ++ leBytes64 rb0.x25) ∗
  ptsTo (spSaved + 48#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spSaved + 64#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spSaved + 80#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

/-- Standard `AbiCallOk` return postcondition parameterized by spatial body `Q`. -/
@[expose] def AbiRetPost (rb0 : MachineRegs) (stackCap : Nat) (Q : SepProp) :
    BitVec 64 → SepProp :=
  fun pc' =>
    ⌜pc' = rb0.x30⌝ ∗
    ∃ₛ rb' : MachineRegs,
      ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
      regsOwn rb' ∗
      StackBelow rb0.sp stackCap ∗
      Q

/-- Spatial postcondition of `cliRunSpec` (`rfl`-aligned with `HrmSpecs.cliRunSpec`). -/
@[expose] def RunSpecPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    (sretPtr callPtr storesPtr inputPtr : BitVec 64)
    (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry)
    (input : List (BitVec 8))
    (physFloor slotsFloor : Nat)
    (res : HrmEval (StoresState × List (BitVec 8))) : SepProp :=
  match res with
  | .panic => ⌜False⌝
  | .err =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa
  | .ok (st', out) =>
    ∃ₛ (pa sa : Nat) (np' : BitVec 64) (tp' : List (BitVec 8)),
      ⌜physFloor ≤ pa ∧ slotsFloor ≤ sa⌝ ∗
      CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ ptsToUninit callPtr 56 ∗ ptsToUninit storesPtr 320 ∗
      ptsTo inputPtr dqIn input ∗ CoinsState pl dqTape np' tp' ∗ CliHwStorageInv pl ∗
      openatCap ∗ fsEntries dqFs entries ∗ m.Heap pa sa

/-- Invariant pass-through resources across `run` return assembly. -/
@[expose] def RunPassthroughFrame (pl : LinkPlacement)
    (callPtr inputPtr np' : BitVec 64) (dqIn dqFs dqTape : Dfrac)
    (entries : FsPath → Option FsEntry) (input tp' : List (BitVec 8)) : SepProp :=
  ptsToUninit callPtr 56 ∗
  ptsTo inputPtr dqIn input ∗
  CoinsState pl dqTape np' tp' ∗
  CliHwStorageInv pl ∗
  openatCap ∗
  fsEntries dqFs entries

theorem pack_runSpecPost_err {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    {sretPtr callPtr storesPtr inputPtr np' : BitVec 64}
    {dqIn dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {input tp' : List (BitVec 8)} {physFloor slotsFloor pa sa : Nat}
    (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa) :
    (CliRunResultOwn pl m.Block sretPtr none ∗ ptsToUninit storesPtr 320 ∗
      RunPassthroughFrame pl callPtr inputPtr np' dqIn dqFs dqTape entries input tp' ∗
      m.Heap pa sa) ⊢
      RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
        physFloor slotsFloor .err := by
  dsimp only [RunSpecPost, RunPassthroughFrame]
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_cancel)

theorem pack_runSpecPost_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl)
    {sretPtr callPtr storesPtr inputPtr np' : BitVec 64}
    {dqIn dqFs dqTape : Dfrac} {entries : FsPath → Option FsEntry}
    {st' : StoresState} {input out tp' : List (BitVec 8)} {physFloor slotsFloor pa sa : Nat}
    (hpa : physFloor ≤ pa) (hsa : slotsFloor ≤ sa) :
    (CliRunResultOwn pl m.Block sretPtr (some (st', out)) ∗ ptsToUninit storesPtr 320 ∗
      RunPassthroughFrame pl callPtr inputPtr np' dqIn dqFs dqTape entries input tp' ∗
      m.Heap pa sa) ⊢
      RunSpecPost m sretPtr callPtr storesPtr inputPtr dqIn dqFs dqTape entries input
        physFloor slotsFloor (.ok (st', out)) := by
  dsimp only [RunSpecPost, RunPassthroughFrame]
  refine Entails.trans ?_ (sepExists_intro _ pa)
  refine Entails.trans ?_ (sepExists_intro _ sa)
  refine Entails.trans ?_ (sepExists_intro _ np')
  refine Entails.trans ?_ (sepExists_intro _ tp')
  exact pure_sepConj_intro_left ⟨hpa, hsa⟩ (by sep_cancel)

theorem reaches_pack_err_sret {onExit : ProcessOutcome → Prop} (pl : LinkPlacement)
    {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (sretPtr : BitVec 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hperm : P ⊢ ptsToUninit (sretPtr + 8#64) 336 ∗ (ptsTo sretPtr .full (leBytes64 vecNoneNicheWord) ∗ R))
    (hk : Reaches onExit pc (CliRunResultOwn pl block sretPtr none ∗ R) post) :
    Reaches onExit pc P post := by
  refine reaches_mat_uninit (sretPtr + 8#64) 336 hperm fun tail336 hlen => ?_
  refine Reaches.mono_pre ?_ hk
  have hpack : (ptsTo (sretPtr + 8#64) .full tail336 ∗ ptsTo sretPtr .full (leBytes64 vecNoneNicheWord)) ⊢
      CliRunResultOwn pl block sretPtr none := by
    unfold CliRunResultOwn ptsToU64
    refine Entails.trans ?_ (sepExists_intro _ tail336)
    exact pure_sepConj_intro_left ⟨hsret, hlen⟩ (by sep_cancel)
  sep_rw [hpack]; sep_cancel

private theorem dirEntrySliceOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (basePtr : BitVec 64) (dq : Dfrac) :
    ∀ entries, DirEntrySliceOwn block basePtr dq entries =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn block basePtr dq entries
  | [] => rfl
  | (_, _) :: rest => by
    dsimp only [DirEntrySliceOwn, LibsignalBinary.Proofs.Cli.StoresDrop1.DirEntrySliceOwn]
    rw [dirEntrySliceOwn_to_drop block (basePtr + 48#64) dq rest]

private theorem dirOwn_to_drop (block : BitVec 64 → Nat → SepProp)
    (ptr pathPtr : BitVec 64) (pathLen : Nat) (dq : Dfrac)
    (changed : List (List (BitVec 8) × List (BitVec 8))) :
    DirOwn block ptr pathPtr pathLen dq changed =
      LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn block ptr pathPtr pathLen dq changed := by
  unfold DirOwn LibsignalBinary.Proofs.Cli.StoresDrop1.DirOwn
  congr 1; ext cap; congr 1; ext bufPtr
  by_cases hc : cap = 0
  · simp [hc]
  · simp [hc, dirEntrySliceOwn_to_drop]

private def toDropStoresState (st : StoresState) :
    LibsignalBinary.Proofs.Cli.StoresDrop1.StoresState :=
  { identityOwn := st.identityOwn
    identityPeers := st.identityPeers
    signed := st.signed
    kyberOneTime := st.kyberOneTime
    kyberLastResort := st.kyberLastResort
    oneTime := st.oneTime
    sessions := st.sessions
    pubDir := st.pubDir }

private theorem storesOwn_to_drop (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (st : StoresState) :
    StoresOwn pl block ptr dq st =
      LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn pl block ptr dq (toDropStoresState st) := by
  unfold StoresOwn LibsignalBinary.Proofs.Cli.StoresDrop1.StoresOwn toDropStoresState
  simp only [dirOwn_to_drop]

/-! ## 2. `RawHeapBuf` Deallocation Helpers -/

/-- Uninitialized heap buffer token (`emp` when `cap = 0`, `ptr ≠ 0 ∗ ptsToUninit ∗ block` when `cap ≠ 0`). -/
@[expose] def RawHeapBuf (block : BitVec 64 → Nat → SepProp)
    (cap : Nat) (ptr : BitVec 64) : SepProp :=
  if cap = 0 then emp
  else ⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap

theorem rawHeapBuf_zero (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64) :
    RawHeapBuf block 0 ptr = emp := rfl

theorem reaches_raw_ne_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) {cap : Nat} (ptr : BitVec 64) (hc : cap ≠ 0)
    (hperm : P ⊢ RawHeapBuf block cap ptr ∗ R)
    (hk : ptr ≠ 0#64 → Reaches onExit pc (ptsToUninit ptr cap ∗ block ptr cap ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  have hrw : RawHeapBuf block cap ptr = (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap) := by
    dsimp only [RawHeapBuf]; simp only [hc, ↓reduceIte]
  rw [hrw, sepConj_assoc]
  exact Reaches.pure_left (fun hne => Reaches.mono_pre (by sep_perm) (hk hne))

theorem reaches_vecTail_to_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (cap : Nat) (ptr : BitVec 64) (bs : List (BitVec 8))
    (hle : bs.length ≤ cap) (hne : ptr ≠ 0#64) (hbnd : ptr.toNat + cap ≤ 2 ^ 64)
    (hperm : P ⊢ (ptsTo ptr .full bs ∗ VecU8Tail block cap ptr .full bs) ∗ R)
    (hk : Reaches onExit pc (RawHeapBuf block cap ptr ∗ R) post) :
    Reaches onExit pc P post := by
  have _ := hbnd
  refine Reaches.mono_pre hperm ?_
  by_cases hc : cap = 0
  · subst hc
    have hbs0 : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hbs0
    dsimp only [VecU8Tail, RawHeapBuf] at hk ⊢
    simp only [↓reduceIte, ptsTo_nil] at hk ⊢
    exact Reaches.mono_pre (by sep_cancel) hk
  · dsimp only [VecU8Tail, RawHeapBuf] at hk ⊢
    simp only [hc, ↓reduceIte] at hk ⊢
    refine reaches_forget_ptsTo ptr bs.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine reaches_merge_uninit ptr bs.length (cap - bs.length) (by omega)
      (by sep_frame; exact Entails.rfl) ?_
    rw [show bs.length + (cap - bs.length) = cap by omega]
    refine Reaches.mono_pre ?_ hk
    have hp : (ptsToUninit ptr cap ∗ block ptr cap) ⊢
        (⌜ptr ≠ 0#64⌝ ∗ ptsToUninit ptr cap ∗ block ptr cap) :=
      pure_sepConj_intro_left hne (by sep_cancel)
    sep_rw [hp]; sep_cancel

theorem reaches_open_vec_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ RustVecU8Own block hdrPtr .full bs ∗ R)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64),
      hdrPtr.toNat + 24 ≤ 2 ^ 64 → bs.length ≤ cap → cap < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 cap) ∗
          ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsToU64 (hdrPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          RawHeapBuf block cap bufPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre (Entails.trans hperm
    (sepConj_mono_left R (rustVecU8Own_open_slice block hdrPtr .full bs))) ?_
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro cap
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨hhdr, hle, hc63, hne, hbnd, _⟩
  exact reaches_vecTail_to_raw block cap bufPtr bs hle hne hbnd
    (by sep_frame; exact Entails.rfl)
    (Reaches.mono_pre (by sep_perm) (hk cap bufPtr hhdr hle hc63 hne hbnd))

theorem reaches_open_boxSlice_raw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (block : BitVec 64 → Nat → SepProp) (hdrPtr : BitVec 64) (bs : List (BitVec 8))
    (hperm : P ⊢ RustBoxSliceOwn block hdrPtr .full bs ∗ R)
    (hk : ∀ bufPtr : BitVec 64,
      hdrPtr.toNat + 16 ≤ 2 ^ 64 → bs.length < 2 ^ 63 →
      bufPtr ≠ 0#64 → bufPtr.toNat + bs.length ≤ 2 ^ 64 →
      Reaches onExit pc
        (ptsToU64 hdrPtr .full bufPtr ∗
          ptsToU64 (hdrPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
          RawHeapBuf block bs.length bufPtr ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  unfold RustBoxSliceOwn
  rw [AtomSep.sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc]; apply Reaches.pure_left
  rintro ⟨hhdr, hlen63, hne, hbnd⟩
  have hk' := hk bufPtr hhdr hlen63 hne hbnd
  by_cases hl0 : bs.length = 0
  · rw [hl0] at hk' ⊢
    dsimp only [RawHeapBuf] at hk' ⊢
    simp only [↓reduceIte] at hk' ⊢
    exact Reaches.mono_pre (by sep_perm) hk'
  · dsimp only [RawHeapBuf] at hk' ⊢
    simp only [hl0, ↓reduceIte] at hk' ⊢
    refine reaches_forget_ptsTo bufPtr bs.length (by sep_frame; exact Entails.rfl) rfl ?_
    refine Reaches.mono_pre ?_ hk'
    have hp : (ptsToUninit bufPtr bs.length ∗ block bufPtr bs.length) ⊢
        (⌜bufPtr ≠ 0#64⌝ ∗ ptsToUninit bufPtr bs.length ∗ block bufPtr bs.length) :=
      pure_sepConj_intro_left hne (by sep_cancel)
    sep_rw [hp]; sep_perm

/-! ## 3. Terminal Return (`+0x2c84`) & Tail-Deallocation (`+0x0180`) Epilogues -/

private theorem reaches_free_saved96 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (rb0 : MachineRegs) (remCap : Nat) (hsp96 : 96 ≤ rb0.sp.toNat)
    (hperm : P ⊢ (StackBelow (rb0.sp - 96#64) (remCap + 10736) ∗
      RunSavedRegs (rb0.sp - 96#64) rb0) ∗ R)
    (hk : Reaches onExit pc (StackBelow rb0.sp ((remCap + 10736) + 96) ∗ R) post) :
    Reaches onExit pc P post := by
  refine Reaches.mono_pre hperm ?_
  dsimp only [RunSavedRegs]
  have hl16 (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := rfl
  refine reaches_forget_ptsTo (rb0.sp - 96#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) + 16#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit (rb0.sp - 96#64) 16 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) + 32#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit (rb0.sp - 96#64) 32 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) + 48#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit (rb0.sp - 96#64) 48 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) + 64#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit (rb0.sp - 96#64) 64 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_ptsTo ((rb0.sp - 96#64) + 80#64) 16 (by sep_frame; exact Entails.rfl) (hl16 _ _) ?_
  refine reaches_merge_uninit (rb0.sp - 96#64) 80 16 (by decide) (by sep_frame; exact Entails.rfl) ?_
  rw [show (80 : Nat) + 16 = 96 from rfl]
  have hfree := stackBelow_free_uninit (sp := rb0.sp) (rem := remCap + 10736) (frame := 96) hsp96
  refine Reaches.mono_pre ?_ hk
  refine Entails.trans (by sep_perm : _ ⊢
    (StackBelow (rb0.sp - 96#64) (remCap + 10736) ∗ ptsToUninit (rb0.sp - 96#64) 96) ∗ R) ?_
  rw [hfree]; exact Entails.rfl

set_option maxHeartbeats 400000 in
/-- Terminal epilogue `+0x2c84..+0x2ca4`: restores `sp`, `x19..x30`, frees `RunSavedRegs`, and returns. -/
theorem run_ret_2c84 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (rb0 rb : MachineRegs) (remCap : Nat) (Q : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0)
    (hsp96 : 96 ≤ rb0.sp.toNat)
    (hsp : rb.sp = (rb0.sp - 96#64) - 10736#64)
    (hsimd : RunSimdSaved rb0 rb) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 96#64) (remCap + 10736) ∗
        RunSavedRegs (rb0.sp - 96#64) rb0 ∗ Q)
      (AbiRetPost rb0 ((remCap + 10736) + 96) Q) := by
  have _ := hsp0
  have hrb : rb =
      { rb with sp := (rb0.sp - 96#64) - 10736#64 } := by
    cases rb; dsimp only at hsp; rw [hsp]
  dsimp only [RunSavedRegs, AbiRetPost]
  rw [hrb]
  sym_steps 8
  refine reaches_free_saved96 rb0 remCap hsp96
    (by dsimp only [RunSavedRegs]; sep_frame; exact Entails.rfl) ?_
  sym_step
  refine reaches_drop_ro (CodeAtomLoaded cliRunAtom pl) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbFin
  have hcs_fin : CalleeSavedPreserved rb0 rbFin := by
    rcases hsimd with ⟨v8, v9, v10, v11, v12, v13, v14, v15⟩
    exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := v8, d9_eq := v9, d10_eq := v10, d11_eq := v11,
            d12_eq := v12, d13_eq := v13, d14_eq := v14, d15_eq := v15 }
  sym_pack_post [rbFin]

/-- Tail-deallocation epilogue `+0x0180..+0x01a4`: restores `sp`, `x19..x30`, frees `RunSavedRegs`,
and tail-jumps `b __rust_dealloc` on `(ptr, cap)`. -/
theorem run_tail_dealloc_0180 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (ptr : BitVec 64) (cap pa sa remCap : Nat) (R : SepProp)
    (hpl_d : CliStoresDropPlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp96 : 96 ≤ rb0.sp.toNat)
    (hfree : m.freeStackNeed ≤ (remCap + 10736) + 96)
    (hsp : rb.sp = (rb0.sp - 96#64) - 10736#64)
    (hx0 : rb.x0 = ptr) (hne : ptr ≠ 0#64)
    (hsimd : RunSimdSaved rb0 rb) :
    Reaches onExit (pl.atomAddr cliRunAtom.id + 0x0180#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗
        StackBelow (rb0.sp - 96#64) (remCap + 10736) ∗
        RunSavedRegs (rb0.sp - 96#64) rb0 ∗
        ptsToUninit ptr cap ∗ m.Block ptr cap ∗ m.Heap pa sa ∗ R)
      (AbiRetPost rb0 ((remCap + 10736) + 96) (R ∗ m.Heap pa sa)) := by
  have v1a4 := hpl_d.no_veneers cliRunAtom.id 0x01a4
  have hrb : rb =
      { rb with x0 := ptr, sp := (rb0.sp - 96#64) - 10736#64 } := by
    cases rb; dsimp only at hx0 hsp; rw [hx0, hsp]
  dsimp only [RunSavedRegs, AbiRetPost]
  rw [hrb]
  sym_steps 9
  refine reaches_free_saved96 rb0 remCap hsp96
    (by dsimp only [RunSavedRegs]; sep_frame; exact Entails.rfl) ?_
  sym_step
  refine reaches_drop_ro (CodeAtomLoaded cliRunAtom pl) (by sep_frame; exact Entails.rfl) ?_
  sym_bind_regs rbTail
  have hcs_tail : CalleeSavedPreserved rb0 rbTail := by
    rcases hsimd with ⟨v8, v9, v10, v11, v12, v13, v14, v15⟩
    exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := v8, d9_eq := v9, d10_eq := v10, d11_eq := v11,
            d12_eq := v12, d13_eq := v13, d14_eq := v14, d15_eq := v15 }
  exact reaches_finish_tail_dealloc m rb0 rbTail ptr cap pa sa ((remCap + 10736) + 96)
    hpl_d hrt hm hsp0 hfree rfl hcs_tail ⟨hne, rfl⟩ (by sep_frame)

/-! ## 4. Base Error Cleanup Epilogues Ending at `+0x2c84` (`ReachesAt`) -/

/-- `+0x2c7c..+0x2c84`: calls `drop_glue<Stores>(x19)`. -/
theorem run_drop_stores_2c7c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF storesPtr : BitVec 64) (st' : StoresState)
    (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x2c7c#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v2c80 := hpl_d.no_veneers cliRunAtom.id 0x2c80
  have hrb : rb = { rb with sp := spF, x19 := storesPtr } := by
    cases rb; dsimp only at hsp hx19; rw [hsp, hx19]
  rw [hrb, storesOwn_to_drop]
  sym_steps to 0x2c80
  sym_call (cli_drop_glue_stores_atom_ok m storesPtr (toDropStoresState st') pa sa hpl_d hctx_d hrt hm)
  have hcs := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rbA
  have hsp1 : rbA.sp = spF := rfl
  have hsimd1 : RunSimdSaved rb0 rbA := runSimdSaved_step hcs hsimd
  refine reaches_drop_ro ctx (by sep_frame; exact Entails.rfl) ?_
  sym_pack_post [rbA]

/-- `+0x2c74..+0x2c84`: frees `(ptr, cap)` then calls `drop_glue<Stores>(x19)`. -/
theorem run_dealloc_stores_2c74_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF storesPtr ptr : BitVec 64) (cap : Nat) (st' : StoresState)
    (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx0 : rb.x0 = ptr) (hne : ptr ≠ 0#64)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x2c74#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit ptr cap ∗ m.Block ptr cap ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v2c78 := hpl_d.no_veneers cliRunAtom.id 0x2c78
  have hrb : rb = { rb with sp := spF, x19 := storesPtr, x0 := ptr } := by
    cases rb; dsimp only at hsp hx19 hx0; rw [hsp, hx19, hx0]
  rw [hrb]
  sym_steps to 0x2c78
  sym_call (dealloc_no_refund_in_runtime_ctx m ptr cap pa sa hpl_d hrt hm)
  have hcs := ‹CalleeSavedPreserved _ _›
  sym_bind_regs rbA
  exact Reaches.mono_pre (by sep_perm)
    (run_drop_stores_2c7c_at m rb0 rbA spF storesPtr st' pa sa remCap
      hpl_d hctx_d hrt hm hsp_al hstack rfl rfl
      (runSimdSaved_step hcs hsimd))

private theorem run_err_cleanup_2c68_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF storesPtr pPtr : BitVec 64) (pCap : Nat)
    (st' : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x2c68#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pPtr ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have _ := hsp_bnd
  have hrb : rb = { rb with sp := spF, x19 := storesPtr } := by
    cases rb; dsimp only at hsp hx19; rw [hsp, hx19]
  rw [hrb]
  sym_steps to 0x2c6c
  sym_branch hcbzP
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzP
    subst hp0; rw [rawHeapBuf_zero]
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_drop_stores_2c7c_at m rb0 rbB spF storesPtr st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hstack rfl rfl hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hcbzP
    refine reaches_raw_ne_zero m.Block pPtr hp_ne (by sep_frame; exact Entails.rfl) fun hp_ptr_ne => ?_
    sym_steps to 0x2c74
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_dealloc_stores_2c74_at m rb0 rbB spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hstack rfl rfl rfl hp_ptr_ne hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

/-- `+0x2c54..+0x2c84`: frees `bundle` (`x24=bCap, x22=bPtr`), `remote.name` (`spF+0x2a0..0x2b0`),
and drops `Stores` (`x19`). -/
theorem run_err_cleanup_2c54_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF storesPtr bPtr pPtr : BitVec 64) (bCap pCap : Nat)
    (st' : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap)
    (hb63 : bCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr)
    (hx22 : rb.x22 = bPtr) (hx24 : rb.x24 = BitVec.ofNat 64 bCap)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x2c54#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pPtr ∗
        RawHeapBuf m.Block bCap bPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x2a0#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x2a8#64) .full pPtr ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v2c64 := hpl_d.no_veneers cliRunAtom.id 0x2c64
  have hrb : rb =
      { rb with sp := spF, x19 := storesPtr, x22 := bPtr, x24 := BitVec.ofNat 64 bCap } := by
    cases rb; dsimp only at hsp hx19 hx22 hx24; rw [hsp, hx19, hx22, hx24]
  rw [hrb]
  sym_branch hcbzB
  · have hb0 : bCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzB
    subst hb0; rw [rawHeapBuf_zero, AtomSep.emp_sepConj]
    sym_bind_regs rbA
    exact Reaches.mono_pre (by sep_perm)
      (run_err_cleanup_2c68_at m rb0 rbA spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl hsimd)
  · have hb_ne : bCap ≠ 0 := fun h0 => by subst h0; simp at hcbzB
    refine reaches_raw_ne_zero m.Block bPtr hb_ne (by sep_frame; exact Entails.rfl) fun hb_ptr_ne => ?_
    sym_steps to 0x2c64
    sym_call (dealloc_no_refund_in_runtime_ctx m bPtr bCap pa sa hpl_d hrt hm)
    have hcs := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rbA
    exact Reaches.mono_pre (by sep_perm)
      (run_err_cleanup_2c68_at m rb0 rbA spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl
        (runSimdSaved_step hcs hsimd))

/-- `+0x0ba8..+0x2c84`: frees `remote.name` (`spF+0x320..0x330`) and drops `Stores` (`x19`). -/
theorem run_err_cleanup_0ba8_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF storesPtr pPtr : BitVec 64) (pCap : Nat)
    (st' : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0ba8#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        RawHeapBuf m.Block pCap pPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have _ := hsp_bnd
  have hrb : rb = { rb with sp := spF, x19 := storesPtr } := by
    cases rb; dsimp only at hsp hx19; rw [hsp, hx19]
  rw [hrb]
  sym_steps to 0x0bac
  sym_branch hcbzP
  · have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzP
    subst hp0; rw [rawHeapBuf_zero]
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_drop_stores_2c7c_at m rb0 rbB spF storesPtr st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hstack rfl rfl hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have hp_ne : pCap ≠ 0 := fun h0 => by subst h0; simp at hcbzP
    refine reaches_raw_ne_zero m.Block pPtr hp_ne (by sep_frame; exact Entails.rfl) fun hp_ptr_ne => ?_
    sym_steps to 0x2c74
    sym_bind_regs rbB
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_dealloc_stores_2c74_at m rb0 rbB spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hstack rfl rfl rfl hp_ptr_ne hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

/-- `+0x0b8c..+0x2c84`: writes `-1` to `sretPtr` (`x20`), frees `me.name` (`x21=lCap, x28=lPtr`),
and continues at `run_err_cleanup_0ba8_at`. -/
theorem run_err_cleanup_0b8c_at {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (rb0 rb : MachineRegs) (spF sretPtr storesPtr lPtr pPtr : BitVec 64) (lCap pCap : Nat)
    (st' : StoresState) (pa sa remCap : Nat)
    (hpl_d : CliStoresDropPlacement pl) (hctx_d : ctx ⊢ CliStoresDropLoadedCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
    (hsp_al : spF.toNat % 16 = 0) (hsp_bnd : spF.toNat + 10736 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 344 ≤ 2 ^ 64)
    (hstack : 96 + m.freeStackNeed ≤ remCap) (hl63 : lCap < 2 ^ 63) (hp63 : pCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx19 : rb.x19 = storesPtr) (hx20 : rb.x20 = sretPtr)
    (hx21 : rb.x21 = BitVec.ofNat 64 lCap) (hx28 : rb.x28 = lPtr)
    (hsimd : RunSimdSaved rb0 rb) :
    ReachesAt onExit
      (pl.atomAddr cliRunAtom.id + 0x0b8c#64)
      (pl.atomAddr cliRunAtom.id + 0x2c84#64)
      (ctx ∗ CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb ∗ StackBelow spF remCap ∗
        ptsToUninit sretPtr 344 ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        RawHeapBuf m.Block lCap lPtr ∗ RawHeapBuf m.Block pCap pPtr ∗
        StoresOwn pl m.Block storesPtr .full st' ∗ m.Heap pa sa)
      (∃ₛ rb1 : MachineRegs,
        ⌜rb1.sp = spF ∧ RunSimdSaved rb0 rb1⌝ ∗
        CodeAtomLoaded cliRunAtom pl ∗ regsOwn rb1 ∗ StackBelow spF remCap ∗
        CliRunResultOwn pl m.Block sretPtr none ∗
        ptsToU64 (spF + 0x320#64) .full (BitVec.ofNat 64 pCap) ∗
        ptsToU64 (spF + 0x328#64) .full pPtr ∗
        ptsToUninit storesPtr 320 ∗ m.Heap pa sa) := by
  unfold ReachesAt
  have v0ba4 := hpl_d.no_veneers cliRunAtom.id 0x0ba4
  have hrb : rb =
      { rb with sp := spF, x19 := storesPtr, x20 := sretPtr,
                x21 := BitVec.ofNat 64 lCap, x28 := lPtr } := by
    cases rb; dsimp only at hsp hx19 hx20 hx21 hx28; rw [hsp, hx19, hx20, hx21, hx28]
  rw [ptsToUninit_add (addr := sretPtr) (m := 8) (n := 336) (by decide), hrb]
  sym_steps to 0x0b94
  refine reaches_pack_err_sret pl m.Block sretPtr hsret (by sep_frame; exact Entails.rfl) ?_
  sym_branch hcbzL
  · have hl0 : lCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcbzL
    subst hl0; rw [rawHeapBuf_zero]
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_0ba8_at m rb0 rbA spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl hsimd)
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])
  · have hl_ne : lCap ≠ 0 := fun h0 => by subst h0; simp at hcbzL
    refine reaches_raw_ne_zero m.Block lPtr hl_ne (by sep_frame; exact Entails.rfl) fun hl_ptr_ne => ?_
    sym_steps to 0x0ba4
    sym_call (dealloc_no_refund_in_runtime_ctx m lPtr lCap pa sa hpl_d hrt hm)
    have hcs := ‹CalleeSavedPreserved _ _›
    sym_bind_regs rbA
    exact reaches_bind_framed (by sep_frame; exact Entails.rfl)
      (run_err_cleanup_0ba8_at m rb0 rbA spF storesPtr pPtr pCap st' pa sa remCap
        hpl_d hctx_d hrt hm hsp_al hsp_bnd hstack hp63 rfl rfl
        (runSimdSaved_step hcs hsimd))
      (by sym_open_inv as ⟨rb1, h1, h2⟩; sym_pack_post [rb1])

end LibsignalBinary.Proofs.Cli.MainRunEpilogue1
