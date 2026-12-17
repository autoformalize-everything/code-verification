/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.CcTable
public import ProofLib.ABI.V2
public import ProofLib.Arm64.V4.Upper
public import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import ProofLib.Sep.Focus
import ProofLib.Pure.Bytes

/-!
# Shared `ProofLib.V4.Shallow` Helpers (`VerifiedLibraries.RustStd.Proofs.ShallowHelpers`)

Reusable `ProofLib.V4.Shallow` glue bridging `ProofLib.Arm64.V4.Arm64ShallowBridges` to
`VerifiedLibraries/RustStd/Proofs/` (`Role::Proof`, `0 TCB`):
1. `ShallowState` (`shallowStateOfSep`) and N-origin `MemState` builders (`memStateOfEntries`,
   `memStateEmpty`, `memStateSingle{Mut,Immut}`, `memState1..4`) with `WellSized` / `interp` /
   `Resolves` / `Writable` / `loadVal` lemmas.
2. Persistent `tpidrOwn` duplication helpers (`tpidrOwn_dup_left`, `exists_tpidrOwn_dup`,
   `exists_tpidrOwn_dup_frame`).
3. Direct `AbiCallOk` / `FnSpecAt` ↔ `RegionLiftTerm` / `wpFnTerm` bridges for `NoTpidr`,
   `NoTpidrWith`, `Tpidr`, `TpidrMod16`, `TpidrWith`, `TpidrWithTailAlloca`, `TpidrSplit`,
   and `TpidrCtx`, plus `abiCallOk_materialize_uninit` / `abiCallOk_bupd_post` /
   `frameChunksAbLayout_mod16`.
4. Offset-based `Shallow` load/store steppers (`wpOps_cons_{load,store}_{shallow,world}_off_erased`)
   and `roData_ptsTo_discarded`.
5. Stateful / direct / indirect (`BLR`) / tail-call steppers over `Shallow.interp` and
   `Shallow.interpWorld`.
6. Multi-exit `regionLiftTerm_loop_erased` and pure `Op.isaRaw` steppers (`preserveLow64`, SIMD).
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open _root_.Arm64 _root_.Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges

public section

/-! ## 1. `ShallowState` & N-Origin `MemState` Builders -/

/-- Lift an arbitrary `SepProp` (e.g., allocator heap, `ErrnoOwn`, `StdinInstance`, uninit stack
    slots) directly into `WorldState.user`. -/
@[expose] def shallowStateOfSep : ShallowState SepProp SepProp where
  interpState P := P

@[simp] theorem shallow_interpWorld_sep (w : WorldState SepProp) :
    Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep w =
      (Shallow.interp (L := arm64V4Arch.logic) w.mem ∗ w.user) := rfl

/-- Build a `MemState` from an explicit list of optional `(Origin × Bytes)` entries. -/
@[expose] def memStateOfEntries (entries : List (Option (Origin × Bytes))) : MemState where
  origins := entries.map (Option.map Prod.fst)
  bytes i := match entries[i]? with
    | some (some (_, bs)) => bs
    | _ => []

@[expose] def memStateEmpty : MemState := memStateOfEntries []

@[expose] def memStateSingleMut (p : BitVec 64) (bs : Bytes) : MemState :=
  memStateOfEntries [some (⟨.mut, ⟨p, bs.length⟩⟩, bs)]

@[expose] def memStateSingleImmut (dq : Dfrac) (p : BitVec 64) (bs : Bytes) : MemState :=
  memStateOfEntries [some (⟨.immut dq, ⟨p, bs.length⟩⟩, bs)]

@[expose] def memState1 (o0 : Origin) (b0 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0)]

@[expose] def memState2 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0), some (o1, b1)]

@[expose] def memState3 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes)
    (o2 : Origin) (b2 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0), some (o1, b1), some (o2, b2)]

@[expose] def memState4 (o0 : Origin) (b0 : Bytes) (o1 : Origin) (b1 : Bytes)
    (o2 : Origin) (b2 : Bytes) (o3 : Origin) (b3 : Bytes) : MemState :=
  memStateOfEntries [some (o0, b0), some (o1, b1), some (o2, b2), some (o3, b3)]

@[simp] theorem memStateEmpty_interp :
    Shallow.interp (L := arm64V4Arch.logic) memStateEmpty = emp := rfl

@[simp] theorem memStateEmpty_wellSized : memStateEmpty.WellSized := by
  intro i o h; simp [memStateEmpty, memStateOfEntries] at h

theorem memStateSingleMut_interp (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut p bs) =
      (ptsTo p .full bs ∗ emp) := rfl

theorem memStateSingleMut_interp_eq (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut p bs) = ptsTo p .full bs := by
  rw [memStateSingleMut_interp, sepConj_emp]

theorem memStateSingleMut_wellSized (p : BitVec 64) (bs : Bytes) :
    (memStateSingleMut p bs).WellSized := by
  intro i o h
  match i with
  | 0 => simp [memStateSingleMut, memStateOfEntries] at h; subst h; rfl
  | _ + 1 => simp [memStateSingleMut, memStateOfEntries] at h

theorem memStateSingleImmut_interp_eq (dq : Dfrac) (p : BitVec 64) (bs : Bytes) :
    Shallow.interp (L := arm64V4Arch.logic) (memStateSingleImmut dq p bs) = ptsTo p dq bs := by
  change (ptsTo p dq bs ∗ emp) = ptsTo p dq bs
  exact sepConj_emp _

theorem memStateSingleImmut_wellSized (dq : Dfrac) (p : BitVec 64) (bs : Bytes) :
    (memStateSingleImmut dq p bs).WellSized := by
  intro i o h
  match i with
  | 0 => simp [memStateSingleImmut, memStateOfEntries] at h; subst h; rfl
  | _ + 1 => simp [memStateSingleImmut, memStateOfEntries] at h

theorem memStateOfEntries_wellSized (entries : List (Option (Origin × Bytes)))
    (h : ∀ (i : Nat) (o : Origin) (bs : Bytes), entries[i]? = some (some (o, bs)) → bs.length = o.ext.len) :
    (memStateOfEntries entries).WellSized := by
  intro i o ho
  simp only [memStateOfEntries, List.getElem?_map] at ho ⊢
  cases hEntry : entries[i]? with
  | none => simp [hEntry] at ho
  | some opt =>
    cases opt with
    | none => simp [hEntry] at ho
    | some p =>
      simp [hEntry] at ho
      subst ho
      exact h i p.1 p.2 hEntry

theorem resolves_of_origin {os : Origins} {oid off n : Nat} {addr : BitVec 64} {o : Origin}
    (hO : os[oid]? = some (some o)) (hNw : o.ext.NoWrap) (hBnd : off + n ≤ o.ext.len)
    (hAddr : addr = o.ext.base + BitVec.ofNat 64 off) :
    Resolves os addr n ⟨oid, off, n⟩ :=
  ⟨rfl, o, hO, hNw, hBnd, hAddr⟩

theorem writable_of_origin {os : Origins} {oid off n : Nat} {o : Origin}
    (hO : os[oid]? = some (some o)) (hMut : o.kind = .mut) (hNw : o.ext.NoWrap)
    (hBnd : off + n ≤ o.ext.len) :
    Writable os ⟨oid, off, n⟩ :=
  ⟨o, hO, hMut, hNw, hBnd⟩

theorem loadVal_w8_eq {st : MemState} {s : Slice} {b : BitVec 8}
    (h : st.readSlice s = [b]) :
    st.loadVal .w8 s = .int .w8 b := by
  simp [MemState.loadVal, h, Val.decodeLE]

theorem loadVal_w16_eq {st : MemState} {s : Slice} {v : BitVec 16}
    (h : st.readSlice s = Arm64.leBytes16 v) :
    st.loadVal .w16 s = .int .w16 v := by
  simp [MemState.loadVal, h, val_decodeLE_w16]

theorem loadVal_w32_eq {st : MemState} {s : Slice} {v : BitVec 32}
    (h : st.readSlice s = Arm64.leBytes32 v) :
    st.loadVal .w32 s = .int .w32 v := by
  simp [MemState.loadVal, h, val_decodeLE_w32]

theorem loadVal_w64_eq {st : MemState} {s : Slice} {v : BitVec 64}
    (h : st.readSlice s = Arm64.leBytes64 v) :
    st.loadVal .w64 s = .int .w64 v := by
  simp [MemState.loadVal, h, val_decodeLE_w64]

/-! ## 2. Persistent `tpidrOwn` Duplication & Stack/ROData Helpers -/

/-- Duplicate a persistent `tpidrOwn .discarded tp` token alongside any spatial resource `P`. -/
theorem tpidrOwn_dup_left (tp : BitVec 64) (P : SepProp) :
    (tpidrOwn .discarded tp ∗ P) ⊢
      (tpidrOwn .discarded tp ∗ (tpidrOwn .discarded tp ∗ P)) := by
  have hDup : tpidrOwn .discarded tp ⊢ tpidrOwn .discarded tp ∗ tpidrOwn .discarded tp :=
    Entails.of_eq (pers_dup (tpidrOwn .discarded tp))
  exact Entails.trans (sepConj_mono_left P hDup) (by sep_perm)

/-- Extract a duplicate persistent `tpidrOwn .discarded tp` witness from any existential
    `∃ₛ tp, tpidrOwn .discarded tp ∗ P tp` while keeping the original existential intact. -/
theorem exists_tpidrOwn_dup (P : BitVec 64 → SepProp) :
    (∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ P tp) ⊢
      ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗
        (∃ₛ (tp' : BitVec 64), tpidrOwn .discarded tp' ∗ P tp') := by
  refine sepExists_elim fun tp => ?_
  refine Entails.trans (tpidrOwn_dup_left tp (P tp)) ?_
  refine Entails.trans ?_ (sepExists_intro _ tp)
  exact sepConj_mono_right _ (sepExists_intro (fun tp' => tpidrOwn .discarded tp' ∗ P tp') tp)

/-- Lift a `tpidrOwn` duplication witness `A ⊢ ∃ₛ tp, tpidrOwn .discarded tp ∗ A` across a
    framed resource `A ∗ F`. -/
theorem exists_tpidrOwn_dup_frame {A F : SepProp}
    (hA : A ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ A) :
    (A ∗ F) ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ (A ∗ F) := by
  refine Entails.trans (sepConj_mono_left F hA) ?_
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  exact sepExists_mono fun tp => by sep_perm

/-- Extract a `ptsTo` with `Dfrac.discarded` from a relocation-free `RODataAtomLoaded`. -/
theorem roData_ptsTo_discarded (ro : ObjDataAtom) (pl : LinkPlacement)
    (hrel : ro.relocs = [] := by rfl)
    (hlen : ro.bytes.length = ro.size := by decide) :
    RODataAtomLoaded ro pl ⊢ ptsTo (pl.atomAddr ro.id) .discarded ro.bytes :=
  @ObjLink.roDataAtomLoaded_noRelocs ro pl hrel hlen

/-- Materialize a caller-supplied `ptsToUninit` buffer into `ptsTo` with existential initial bytes
    before invoking an `AbiCallOk` proof. -/
theorem abiCallOk_materialize_uninit {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (addr : BitVec 64) (len : Nat) (restPre : MachineRegs → SepProp)
    (hSplit : ∀ rb, spec.pre rb ⊢ ptsToUninit addr len ∗ restPre rb)
    (hRejoin : ∀ (bs : List (BitVec 8)), bs.length = len →
      AbiCallOk onExit entry ctx
        { stackNeed := spec.stackNeed
          pre := fun rb => ptsTo addr .full bs ∗ restPre rb
          post := spec.post } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff]
  intro rb cap hsp hcap
  refine Reaches.conseq (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hSplit rb))))
    (fun _ => Entails.refl _) ?_
  refine Reaches.conseq (by sep_perm :
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsToUninit addr len ∗ restPre rb) ⊢
      ptsToUninit addr len ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ restPre rb))
    (fun _ => Entails.refl _) ?_
  refine Reaches.materialize_uninit addr len fun bs hlen => ?_
  refine Reaches.conseq (by sep_perm :
      ptsTo addr .full bs ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ restPre rb) ⊢
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ (ptsTo addr .full bs ∗ restPre rb))
    (fun _ => Entails.refl _)
    (AbiCallOk.def_iff.mp (hRejoin bs hlen) rb cap hsp hcap)

/-- Absorb a `|==>` update in an `AbiSpec` postcondition (e.g., reclaiming initialized bytes back to
    `ptsToUninit` on return). -/
theorem abiCallOk_bupd_post {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {flavor : AbiFlavor}
    (h : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := spec.pre
        post := fun rb rb' => |==> spec.post rb rb' } flavor) :
    AbiCallOk onExit entry ctx spec flavor := by
  rw [AbiCallOk.def_iff] at h ⊢
  intro rb cap hsp hcap
  refine Reaches.bupd_post ?_
  refine Reaches.conseq (Entails.refl _) (fun _ => ?_) (h rb cap hsp hcap)
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans (sepExists_mono fun rb' => ?_) (bupd_sepExists _)
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  refine Entails.trans ?_ (bupd_frame_l _ _)
  refine sepConj_mono_right _ ?_
  exact bupd_frame_l _ _

/-! ## 3. `AbiCallOk` / `FnSpecAt` ↔ `RegionLiftTerm` / `wpFnTerm` Bridges -/

/-- Lift a `RegionLiftTerm` proof directly into an arbitrary `AbiSpec` via
    `Arm64AbiLowerSoundTermNoTpidr` (zero `SepNoTpidr` or `tpidrOwn` obligations). -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidr {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args ab,
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      pre ab args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      refine Entails.trans (hPre args ab) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hGoal
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- `fn.allocas = []` specialization of `abiCallOk_of_regionLiftTerm_abiSpec_noTpidr`. -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidr_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hPre : ∀ args,
      v4Spec.pre args ⊢
        ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      pre args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (v4Spec.post args) (v4Spec.post args)
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
      rw [hAllocaEmp, sepConj_emp]
      refine Entails.trans (hPre args) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (Entails.trans hGoal ?_)
      exact wpBlockTerm_mono arm64V4Arch .erased _ _ _ _
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ _ h => h) _ _
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- Lift a `RegionLiftTerm` proof directly into an arbitrary `AbiSpec` via
    `Arm64AbiLowerSoundTermNoTpidrWith` (exposing `abPred ab`, e.g. `FrameChunksAbLayout`). -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : (AllocaId → BitVec 64) → List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args ab, abPred ab →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜pre ab args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      abPred ab → pre ab args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
      refine Entails.trans (hPre args ab hAb) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hAb hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hGoal
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- `fn.allocas = []` specialization of `abiCallOk_of_regionLiftTerm_abiSpec_noTpidrWith`. -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_noTpidrWith_noAllocas {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop}
    {fn : V4Fn} {stSpec : ShallowState U SepProp} {rv : RegionView}
    {pre : List Val → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hAbiPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hAbiPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPre : ∀ args,
      v4Spec.pre args ⊢
        ∃ₛ w : WorldState U, ⌜pre args w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (args : List Val) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      abPred ab → pre args w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
        (v4Spec.post args) (v4Spec.post args)
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = args ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk : AbiCallOk onExit entry ctx (V4CallSpec.toAbiSpec cc stackNeed v4Spec) flavor :=
    abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
      have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
      rw [hAllocaEmp, sepConj_emp]
      refine Entails.trans (hPre args) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
      have hL := hLift args ab w0 hAb hPre0
      change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun rets => |==> (emp ∗ v4Spec.post args rets))
          (fun out _ => onExit out) fn.entry args
      rw [← hEntry]
      have hGoal := hL args w0 emp ⟨rfl, rfl⟩
        (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (Entails.trans hGoal ?_)
      exact wpBlockTerm_mono arm64V4Arch .erased _ _ _ _
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
        (fun _ _ h => h) _ _
  exact AbiCallOk.conseq hStack hAbiPre hAbiPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidr`. -/
theorem abiCallOk_of_v4_noTpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidr hLower hWp
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidr` when `fn.allocas = []`. -/
theorem abiCallOk_of_v4_noTpidr_noAllocas {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      v4Spec.pre args ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (v4Spec.post args) (v4Spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
    have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
    rw [hAllocaEmp, sepConj_emp]
    refine Entails.trans (hWp args ab) ?_
    exact wpFnTerm_mono arm64V4Arch .erased _ _ _ _
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ _ h => h) _
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidrWith` (exposes `abPred ab`). -/
theorem abiCallOk_of_v4_noTpidrWith {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower hWp
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Direct `wpFnTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermNoTpidrWith` when `fn.allocas = []`. -/
theorem abiCallOk_of_v4_noTpidrWith_noAllocas {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hAllocas : fn.allocas = [])
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermNoTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64), abPred ab →
      v4Spec.pre args ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } fn ab
          (v4Spec.post args) (v4Spec.post args) (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hOk := abiCallOk_of_abiLowerSoundTermNoTpidrWith hLower fun args ab hAb => by
    have hAllocaEmp : allocaRes fn.allocas ab = emp := by rw [hAllocas]; rfl
    rw [hAllocaEmp, sepConj_emp]
    refine Entails.trans (hWp args ab hAb) ?_
    exact wpFnTerm_mono arm64V4Arch .erased _ _ _ _
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ => Entails.trans (Entails.of_eq (emp_sepConj _).symm) (bupd_intro _))
      (fun _ _ h => h) _
  exact AbiCallOk.conseq hStack hPre hPost hOk

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into any `AbiSpec` with `SepNoTpidr`. -/
theorem abiCallOk_of_v4_tpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  abiCallOk_of_abiLowerSoundTermTpidr_conseq hStack hPre hPost hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrMod16` into any `AbiSpec`. -/
theorem abiCallOk_of_v4_tpidrMod16 {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    [∀ args, SepNoTpidr (v4Spec.pre args)] [∀ args rets, SepNoTpidr (v4Spec.post args rets)]
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  abiCallOk_of_abiLowerSoundTermTpidrMod16_conseq hStack hPre hPost hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrWith` into an `AbiSpec` whose
    precondition duplicates `tpidrOwn .discarded tp` (zero `SepNoTpidr` instances needed). -/
theorem abiCallOk_of_v4_tpidrWith {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  have hCap' : stackNeed ≤ cap := Nat.le_trans hStack hcap
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb)))) ?_
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (by
      refine Entails.trans (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
      exact sepExists_mono fun tp => by sep_perm) ?_
  refine Reaches.exists_left fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp hCap'
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro (hWp tp rb ab hAb)))))
  · refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs
      (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs))))

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into an `AbiSpec` whose precondition
    duplicates `tpidrOwn .discarded tp`. -/
theorem abiCallOk_of_v4_tpidrSplit {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  have hLowerWith : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor
      (fun _ => True) fn := fun tp rb cap p1 p2 hsp hcap => by
    obtain ⟨ab, hR⟩ := hLower tp rb cap p1 p2 hsp hcap
    exact ⟨ab, trivial, hR⟩
  exact abiCallOk_of_v4_tpidrWith hStack hPreSplit hPost hLowerWith fun tp rb ab _ => hWp tp rb ab

/-- `RegionLiftTerm` → `AbiCallOk` via `Arm64AbiLowerSoundTermTpidrWith`. -/
theorem abiCallOk_of_regionLiftTerm_abiSpec_tpidrWith {U : Type}
    {onExit : ProcessOutcome → Prop} {entry : BitVec 64} {ctx : SepProp}
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {stSpec : ShallowState U SepProp} {rv : RegionView}
    {preP : (AllocaId → BitVec 64) → MachineRegs → WorldState U → Prop}
    {exitPost : RegionPost U} {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hAbiPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWith onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hPack : ∀ rb ab, abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        ∃ₛ w : WorldState U, ⌜preP ab rb w⌝ ∗ Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w)
    (hLift : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64) (w0 : WorldState U),
      abPred ab → preP ab rb w0 →
      RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
        (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
        (fun out _ => onExit out)
        stSpec rv (fun entryArgs w => entryArgs = readCallConvArgs cc rb ∧ w = w0) exitPost)
    (hEntry : rv.entry = fn.entry)
    (hExitEmpty : ∀ b bArgs w, b ∈ rv.exits → ¬ exitPost b bArgs w) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  refine abiCallOk_of_v4_tpidrWith hStack hPreSplit hAbiPost hLower fun tp rb ab hAb => ?_
  refine Entails.trans (hPack rb ab hAb) (sepExists_elim fun w0 => pure_sepConj_elim_left fun hPre0 => ?_)
  have hL := hLift tp rb ab w0 hAb hPre0
  change Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w0 ⊢
    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
      (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
      (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
      (fun out _ => onExit out) fn.entry (readCallConvArgs cc rb)
  rw [← hEntry]
  have hGoal := hL (readCallConvArgs cc rb) w0 emp ⟨rfl, rfl⟩
    (fun b bArgs w hMem hPost => False.elim (hExitEmpty b bArgs w hMem hPost))
  exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) hGoal

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrWithTailAlloca` into an `AbiSpec`. -/
theorem abiCallOk_of_v4_tpidrWithTailAlloca {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} {envCtx : (AllocaId → BitVec 64) → Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {abPred : (AllocaId → BitVec 64) → Prop} {fn : V4Fn}
    {abiSpec : AbiSpec} {post : MachineRegs → List Val → SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPreSplit : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ ∃ₛ (tp : BitVec 64), tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (hPost : ∀ rb rb' : MachineRegs, CalleeSavedPreservedFor flavor rb rb' →
      post rb (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidrWithTailAlloca onExit entry ctx envCtx cc stackNeed flavor abPred fn)
    (hWp : ∀ (tp : BitVec 64) (rb : MachineRegs) (ab : AllocaId → BitVec 64), abPred ab →
      (abiSpec.pre rb ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased (envCtx ab) { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ post rb rets))
          (fun rets => |==> post rb rets)
          (fun out _ => onExit out) (readCallConvArgs cc rb)) :
    AbiCallOk onExit entry ctx abiSpec flavor := by
  rw [AbiCallOk.def_iff]; intro rb cap hsp hcap
  have hCap' : stackNeed ≤ cap := Nat.le_trans hStack hcap
  refine Reaches.mono_pre
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hPreSplit rb)))) ?_
  refine Reaches.mono_pre
    (P' := ∃ₛ tp : BitVec 64,
      ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ tpidrOwn .discarded tp ∗ abiSpec.pre rb)
    (by
      refine Entails.trans (Q := (∃ₛ tp : BitVec 64, tpidrOwn .discarded tp ∗ abiSpec.pre rb) ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap)) (by sep_perm) ?_
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
      exact sepExists_mono fun tp => by sep_perm) ?_
  refine Reaches.exists_left fun tp => ?_
  obtain ⟨ab, hAb, hReach⟩ := hLower tp rb cap (post rb) (post rb) hsp hCap'
  refine Reaches.conseq ?_ (fun pc' => ?_) hReach
  · refine Entails.trans
      (Q := (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ abiSpec.pre rb) ∗ tpidrOwn .discarded tp)
      (by sep_perm) ?_
    exact sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepImp_intro (hWp tp rb ab hAb)))))
  · refine Entails.trans (sepConj_elim_left _ _) (sepConj_mono_right _ (sepExists_elim fun rb' => ?_))
    refine Entails.trans ?_ (sepExists_intro _ rb')
    refine pure_sepConj_elim_left fun hCs => pure_sepConj_intro_left hCs
      (sepConj_mono_right _ (sepConj_mono_right _ (sepOr_elim (hPost rb rb' hCs) (hPost rb rb' hCs))))

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` when `ctx` supplies `tpidrOwn`. -/
theorem abiCallOk_of_v4_tpidrCtx {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {abiSpec : AbiSpec} {v4Spec : V4CallSpec SepProp}
    (hStack : stackNeed ≤ abiSpec.stackNeed)
    (hPre : ∀ rb : MachineRegs, abiSpec.pre rb ⊢ v4Spec.pre (readCallConvArgs cc rb))
    (hPost : ∀ rb rb' : MachineRegs,
      v4Spec.post (readCallConvArgs cc rb) (readCallConvRets cc rb') ⊢ abiSpec.post rb rb')
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (v4Spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ v4Spec.post args rets))
          (fun out _ => onExit out) args) :
    AbiCallOk onExit entry ctx abiSpec flavor :=
  AbiCallOk.conseq hStack hPre hPost (abiCallOk_of_abiLowerSoundTermTpidr_ctx hTp hLower hWp)

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into `FnSpecAt`. -/
theorem fnSpecAt_of_v4_tpidr {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor} {fn : V4Fn}
    {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidr hSig hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidrMod16` into `FnSpecAt`. -/
theorem fnSpecAt_of_v4_tpidrMod16 {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx] {envCtx : Arm64EnvCtx}
    {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {mod16 : AllocaId → Nat} {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    [∀ args, SepNoTpidr (spec.pre args)] [∀ args rets, SepNoTpidr (spec.post args rets)]
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidrMod16 onExit entry ctx envCtx cc stackNeed flavor mod16 fn)
    (hWp : ∀ (tp : BitVec 64) (args : List Val) (ab : AllocaId → BitVec 64),
      (∀ s : AllocaId, (ab s).toNat % 16 = mod16 s) →
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidrMod16 hSig hLower hWp

/-- Lift a `wpFnTerm` proof + `Arm64AbiLowerSoundTermTpidr` into `FnSpecAt` when `ctx` supplies
    `tpidrOwn .discarded tp`. -/
theorem fnSpecAt_of_v4_tpidrCtx {onExit : ProcessOutcome → Prop}
    {entry : BitVec 64} {ctx : SepProp} [SepPersistent ctx]
    {tp : BitVec 64} (hTp : ctx ⊢ tpidrOwn .discarded tp)
    {envCtx : Arm64EnvCtx} {cc : CallConv Arm64Loc} {stackNeed : Nat} {flavor : AbiFlavor}
    {fn : V4Fn} {spec : V4CallSpec SepProp} {sig : CallSig}
    (hSig : callConvToCallSig? cc stackNeed flavor = some sig)
    (hLower : Arm64AbiLowerSoundTermTpidr onExit entry ctx envCtx cc stackNeed flavor fn)
    (hWp : ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      (spec.pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx { tlsBase := tp } fn ab
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun rets => |==> (allocaRes fn.allocas ab ∗ spec.post args rets))
          (fun out _ => onExit out) args) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec sig spec) :=
  fnSpecAt_of_abiLowerSoundTermTpidr_ctx hTp hSig hLower hWp

/-! ## 4. Offset-Based `Shallow` Load / Store Steppers -/

/-- Step a `Shallow.interp` load at `(oid, off)` by resolving `Slice.mk oid off w.bytes` directly. -/
theorem wpOps_cons_load_shallow_off_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : MemState} {oid : OriginId} {o : Origin} {off : Nat}
    {F : SepProp}
    (hO : st.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap)
    (hWs : st.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (st.loadVal w ⟨oid, off, w.bytes⟩ :: env) k) :
    (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves st.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  exact wpOps_cons_load_shallow_erased (s := s) hAddr hRes hWs hCont

/-- Step a `Shallow.interpWorld` load at `(oid, off)` directly over `WorldState U`. -/
theorem wpOps_cons_load_world_off_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {w : MemW} {addrVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {world : WorldState U} {oid : OriginId} {o : Origin} {off : Nat} {F : SepProp}
    (hO : world.mem.origins[oid]? = some (some o))
    (hNw : o.ext.NoWrap)
    (hWs : world.mem.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
          (world.mem.loadVal w ⟨oid, off, w.bytes⟩ :: env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves world.mem.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  exact wpOps_cons_load_world_erased (s := s) hAddr hRes hWs hCont

/-- Step a `Shallow.interp` store at `(oid, off)` by resolving `Slice.mk oid off w.bytes` directly. -/
theorem wpOps_cons_store_shallow_off_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {st : MemState} {oid : OriginId} {o : Origin} {off : Nat}
    {F : SepProp}
    (hO : st.origins[oid]? = some (some o))
    (hMut : o.kind = .mut)
    (hNw : o.ext.NoWrap)
    (hWs : st.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interp (L := arm64V4Arch.logic)
        (st.storeVal w ⟨oid, off, w.bytes⟩ (envGet env valVar)) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interp (L := arm64V4Arch.logic) st ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves st.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  have hWr : Writable st.origins s := ⟨o, hO, hMut, hNw, hBnd⟩
  exact wpOps_cons_store_shallow_erased (s := s) hAddr hWr hRes hWs hCont

/-- Step a `Shallow.interpWorld` store at `(oid, off)` directly over `WorldState U`. -/
theorem wpOps_cons_store_world_off_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {w : MemW} {addrVar valVar : VarId}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {world : WorldState U} {oid : OriginId} {o : Origin} {off : Nat} {F : SepProp}
    (hO : world.mem.origins[oid]? = some (some o))
    (hMut : o.kind = .mut)
    (hNw : o.ext.NoWrap)
    (hWs : world.mem.WellSized)
    (hAddr : (envGet env addrVar).as64 = o.ext.base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ o.ext.len)
    (hCont :
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec
        (world.withMem (world.mem.storeVal w ⟨oid, off, w.bytes⟩ (envGet env valVar))) ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  let s : Slice := ⟨oid, off, w.bytes⟩
  have hRes : Resolves world.mem.origins (o.ext.base + BitVec.ofNat 64 off) w.bytes s :=
    ⟨rfl, o, hO, hNw, hBnd, rfl⟩
  have hWr : Writable world.mem.origins s := ⟨o, hO, hMut, hNw, hBnd⟩
  exact wpOps_cons_store_world_erased (s := s) hAddr hWr hRes hWs hCont

/-! ## 5. Stateful, Direct, Indirect (`BLR`), & Tail-Call Steppers over `Shallow` -/

/-- Step a direct `.call` over `Shallow.interpWorld` using an arbitrary `V4CallSpec` + frame `F'`. -/
theorem wpOps_cons_call_world_sep_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {sym : SymId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {world : WorldState U} {F F' : SepProp} {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      (spec.pre (envGetList env argVars) ∗ F'))
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F') ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k :=
  wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall hPre hCont

/-- Step an indirect `.callInd` (`BLR`) over `Shallow.interpWorld`. -/
theorem wpOps_cons_callInd_world_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {target : VarId} {cc : CallConvId}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {world : WorldState U} {F F' : SepProp} {tgt : BitVec 64} {spec : V4CallSpec SepProp}
    (hTgt : (envGet env target).as64 = tgt)
    (hCall : envCtx.callsInd tgt cc spec)
    (hPre : (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      (spec.pre (envGetList env argVars) ∗ F'))
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F') ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k := by
  have hCall' : arm64V4Arch.hasCallInd envCtx ((envGet env target).as64) cc spec := by
    rw [hTgt]; exact hCall
  exact wpOps_callInd_erased_rule arm64V4Arch envCtx cfg ab onExit hCall' hPre hCont

/-- Step a `.tailCall` terminator over `Shallow.interpWorld`. -/
theorem wpTerm_tailCall_world_erased {U : Type}
    {envCtx : Arm64EnvCtx} {blkId : BlockId} {jump : BlockId → List Val → SepProp}
    {post tailPost : List Val → SepProp} {stSpec : ShallowState U SepProp}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {world : WorldState U} {F F' : SepProp} {spec : V4CallSpec SepProp}
    (hCall : envCtx.calls sym cc spec)
    (hPre : (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      (spec.pre (envGetList env argVars) ∗ F'))
    (hCont : ∀ rets : List Val,
      (spec.post (envGetList env argVars) rets ∗ F') ⊢ tailPost rets) :
    (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec world ∗ F) ⊢
      wpTerm arm64V4Arch .erased envCtx blkId jump post tailPost (.tailCall sym cc argVars) env :=
  wpTerm_tailCall_erased (A := arm64V4Arch) hCall hPre hCont

/-! ## 6. Multi-Exit `RegionLiftTerm` Loop Wrapper & Pure `Op.isaRaw` Steppers -/

/-- Concise single-block-body multi-exit loop combinator over `RegionLiftTerm`. -/
theorem regionLiftTerm_loop_erased {U : Type}
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → SepProp}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {stSpec : ShallowState U SepProp} {rv : RegionView} {blk : V4Block}
    (inv : List Val → WorldState U → Prop)
    (meas : List Val → WorldState U → Nat)
    (exitPost : RegionPost U)
    (hBlk : fn.blocks[rv.entry]? = some blk)
    (hStep : ∀ (m : Nat) (bArgs : List Val) (w : WorldState U) (F : SepProp),
      inv bArgs w → meas bArgs w = m →
      (∀ (tgt : BlockId) (tArgs : List Val) (w' : WorldState U),
        tgt ∈ (rv.entry :: rv.exits) →
        ((tgt = rv.entry ∧ inv tArgs w' ∧ meas tArgs w' < m) ∨
          (tgt ∈ rv.exits ∧ exitPost tgt tArgs w')) →
        (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w' ∗ F) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit tgt tArgs) →
      (Shallow.interpWorld (L := arm64V4Arch.logic) stSpec w ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx cfg ab onExit blk.ops bArgs.reverse
          (fun env => wpTerm arm64V4Arch .erased envCtx rv.entry
            (wpBlockTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
            post tailPost blk.term env)) :
    RegionLiftTerm arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit
      stSpec rv inv exitPost := by
  refine regionLiftTerm_loop inv meas exitPost fun m => ?_
  refine regionLiftTerm_single_block_erased
    (rv := { entry := rv.entry, bodyBlocks := rv.bodyBlocks, exits := rv.entry :: rv.exits })
    hBlk fun bArgs w F ⟨hInv, hMeas⟩ hExit => ?_
  exact hStep m bArgs w F hInv hMeas hExit

/-- Step `Op.isaRaw 0x118` (`preserveLow64` for AAPCS64 `d8..d15` survival across calls). -/
theorem wpOps_cons_preserveLow64_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {vVar : VarId} {vIn : BitVec 128} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hIn : envGetList env [vVar] = [.v128 vIn])
    (hCont : ∀ vOut : BitVec 128, vOut.truncate 64 = vIn.truncate 64 →
      P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.v128 vOut :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw 0x118 [vVar] :: rest) env k := by
  refine wpOps_cons_isaRaw_erased (eff := .pureUndef) (timing := .ditSafe) (retTys := [.v128]) rfl
    fun outs hRel _ => ?_
  rw [hIn] at hRel
  rcases (arm64RawRel_preserveLow64 cfg [.v128 vIn] outs).mp hRel with ⟨v1, vOut, hEqIn, rfl, hTr⟩
  injection hEqIn with hV1
  injection hV1 with hV1'
  subst hV1'
  exact hCont vOut hTr

/-- Step any deterministic SIMD `Op.isaRaw` (`r ≠ 0x118`) via `arm64RawSimdRel_iff_eval`. -/
theorem wpOps_cons_simd_erased
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {r : RawId} {eff : RawEffect} {timing : RawTiming} {retTy : Ty}
    {argVars : List VarId} {outVal : Val} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {P : SepProp}
    (hTab : arm64RawTable r = some (eff, timing, [retTy]))
    (hDet : ∀ outs : List Val, arm64RawRel cfg r (envGetList env argVars) outs → outs = [outVal])
    (hCont : P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (outVal :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.isaRaw r argVars :: rest) env k := by
  refine wpOps_cons_isaRaw_erased hTab fun outs hRel _ => ?_
  rw [hDet outs hRel]
  exact hCont

end

end VerifiedLibraries.RustStd
