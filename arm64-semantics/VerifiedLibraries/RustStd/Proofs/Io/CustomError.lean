/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Io.CustomErrorCore
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.ABI.RodataReloc
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.CustomErrorV4

/-!
# `std::io::error` Custom Errors & `libstd` Drop Glues (`CustomError`)

ProofLib V4 Shallow proofs (`@[fn_spec]` via `#derive_fn_specs`) for the 4 `std` atoms of
`std::io::error` custom errors and drop glues, plus the `StringError` vtable extractor and
end-to-end `StringError` drop corollary:

1. `string_error_vtable_loaded`: extracts `DynErrorVtableAt` (`drop_glue<StringError>`,
   `size = 24`, `align = 8`, `.discarded`) from `RODataAtomLoaded`.
2. `drop_glue<StringError>` (`24` B, `cc1_0`, tail-call to `___rust_dealloc`).
3. `std::io::error::Error::new::<&str>` (`216` B, `cc3_1`, `48` B frame).
4. `libstd` `drop_glue<io::Error>` (`80` B, `cc1_0`, by-ptr `x0`, all 4 `IoErrorRepr` tags).
5. `libstd` `drop_glue<Result<(), io::Error>>` (`76` B, `cc1_0`, by-value `x0`, `Ok(())` and all
   4 `Err(repr)` tags).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.V4.Shallow
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust

/-! ## Private V4 WP Helpers -/

private theorem pure_elim_bot {Q : SepProp} : (⌜False⌝ : SepProp) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)

private theorem v4_pre_args1 {P : BitVec 64 → SepProp} {Q : List Val → SepProp}
    (h : ∀ x, P x ⊢ Q [.int .w64 x]) (args : List Val) :
    (match args with | [.int .w64 x] => P x | _ => ⌜False⌝) ⊢ Q args := by
  split
  · exact h _
  · exact pure_elim_bot

private theorem v4_pre_args1_r {P : BitVec 64 → SepProp} {R : SepProp} {Q : List Val → SepProp}
    (h : ∀ x, (P x ∗ R) ⊢ Q [.int .w64 x]) (args : List Val) :
    ((match args with | [.int .w64 x] => P x | _ => ⌜False⌝) ∗ R) ⊢ Q args := by
  split
  · exact h _
  · exact Entails.trans (sepConj_elim_left _ _) pure_elim_bot

private theorem v4_pre_args3 {P : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {Q : List Val → SepProp}
    (h : ∀ x y z, P x y z ⊢ Q [.int .w64 x, .int .w64 y, .int .w64 z]) (args : List Val) :
    (match args with | [.int .w64 x, .int .w64 y, .int .w64 z] => P x y z | _ => ⌜False⌝) ⊢ Q args := by
  split
  · exact h _ _ _
  · exact pure_elim_bot

private theorem wpOps_load_ptsToU64 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {addr v : BitVec 64} {dq : Dfrac}
    (hPerm : P ⊢ ptsToU64 addr dq v ∗ F)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (ptsToU64 addr dq v ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w64 v :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  refine Entails.trans hPerm ?_
  have hlen : (leBytes64 v).length = 8 := by simp [leBytes64]
  change (ptsTo addr dq (leBytes64 v) ∗ F) ⊢ _
  refine Entails.trans (sepConj_mono_left F (shallow_ptsTo_noWrap (addr := addr) (dq := dq) (bs := leBytes64 v))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + (leBytes64 v).length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq (leBytes64 v)) ∗ F ⊢
      ⌜addr.toNat + (leBytes64 v).length ≤ 2 ^ 64⌝ ∗ (ptsTo addr dq (leBytes64 v) ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNw => ?_
  let st := memStateSingleImmut dq addr (leBytes64 v)
  rw [← memStateSingleImmut_interp_eq dq addr (leBytes64 v)]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl hNw (memStateSingleImmut_wellSized dq addr (leBytes64 v)) (by rw [hAddr]; simp) (by simp [hlen]) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal .w64 ⟨0, 0, 8⟩ = .int .w64 v := by
    have hread : st.readSlice ⟨0, 0, 8⟩ = leBytes64 v := by
      simp only [st, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
        List.getElem?_cons_zero, List.drop_zero]
      exact List.take_of_length_le (Nat.le_of_eq hlen)
    exact loadVal_w64_eq hread
  rw [hVal]
  exact hRest

private theorem wpOps_store_uninit {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {addr : BitVec 64}
    (hPerm : P ⊢ ptsToUninit addr w.bytes ∗ F)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hRest : (ptsTo addr .full (Val.encodeLE w (envGet env valVar)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  Entails.trans hPerm (wpOps_store_uninit_erased (A := arm64V4Arch) hAddr hRest)

private theorem fnSpecAt_v4_of_abiCallOk_c {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx] {abi : AbiSpec} {nArgs nRets stackNeed : Nat}
    {v4 : V4CallSpec SepProp}
    (hStack : abi.stackNeed ≤ stackNeed)
    (hPre : ∀ rb,
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed .sysv) v4).pre
        ((CallSig.c nArgs nRets stackNeed .sysv).readArgs rb) ⊢ abi.pre rb)
    (hPost : ∀ rb rb', abi.post rb rb' ⊢
      (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed .sysv) v4).post
        ((CallSig.c nArgs nRets stackNeed .sysv).readArgs rb)
        ((CallSig.c nArgs nRets stackNeed .sysv).readRets rb'))
    (hok : AbiCallOk onExit entry ctx abi) :
    ctx ⊢ FnSpecAt onExit entry (V4CallSpec.toCallSpec (CallSig.c nArgs nRets stackNeed .sysv) v4) :=
  fnSpecAt_of_abiCallOk_conseq hStack hPre (fun rb rb' _ => hPost rb rb') hok

private theorem split_uninit_24 (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have s1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have s2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  rw [s1, s2, h16]

private theorem reclaim_vec24_bupd (p c ptr l : BitVec 64) :
    (ptsToU64 p .full c ∗ ptsToU64 (p + 8#64) .full ptr ∗ ptsToU64 (p + 16#64) .full l) ⊢
      |==> ptsToUninit p 24 := by
  have h0 : ptsToU64 p .full c ⊢ |==> ptsToUninit p 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 c)
  have h1 : ptsToU64 (p + 8#64) .full ptr ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 ptr)
  have h2 : ptsToU64 (p + 16#64) .full l ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 l)
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 h2)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [split_uninit_24 p]; exact Entails.rfl

private theorem reclaim_buf_bupd (ptr : BitVec 64) (cap : Nat) (bs : List (BitVec 8))
    (hlen : bs.length ≤ cap) (h264 : cap ≤ 2 ^ 64) :
    (ptsTo ptr .full bs ∗ ptsToUninit (ptr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ⊢
      |==> ptsToUninit ptr cap := by
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full ptr bs)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  have hadd := ptsToUninit_add (addr := ptr) (m := bs.length) (n := cap - bs.length) (by omega)
  have heq : bs.length + (cap - bs.length) = cap := by omega
  rw [heq] at hadd
  exact Entails.of_eq hadd.symm

/-! ## 1. `StringError` Vtable Extractor -/

/-- Extract `DynErrorVtableAt` (`drop_glue<StringError>`, `size = 24`, `align = 8`, `.discarded`)
    from the loaded read-only `StringError` vtable atom. -/
theorem string_error_vtable_loaded (pl : LinkPlacement)
    (hal : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id).toNat % 8 = 0)
    (hnw : (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id).toNat + 24 ≤ 2 ^ 64) :
    RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl ⊢
      DynErrorVtableAt
        (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id)
        (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id)
        24 8 .discarded := by
  have h0 : RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id) .discarded
        (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id) := by
    have hr := roDataAtomLoaded_extract_abs64 lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl 0
      (.atom rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtomId 0) 0
    have hId : rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtomId =
        rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id := rfl
    simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, hId] using hr
  have h8 : RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id + 8#64) .discarded (BitVec.ofNat 64 24) :=
    roDataAtomLoaded_extract_subslice lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl 8 8
  have h16 : RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl ⊢
      ptsToU64 (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id + 16#64) .discarded (BitVec.ofNat 64 8) :=
    roDataAtomLoaded_extract_subslice lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl 16 8
  have hdup1 : RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl ⊢
      (RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl ∗
       RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl) :=
    Entails.of_eq (pers_dup _)
  have hdup2 := sepConj_mono_right (RODataAtomLoaded lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom pl) hdup1
  refine Entails.trans hdup1 (Entails.trans hdup2 ?_)
  unfold DynErrorVtableAt
  refine pure_sepConj_intro_left ⟨hal, hnw, by decide, by decide⟩ ?_
  exact sepConj_mono h0 (sepConj_mono h8 h16)

/-! ## 2. `drop_glue<StringError>` (`24` B, `cc1_0`) -/

/-- Pool-polymorphic contract for `drop_glue<StringError>(sePtr)`:
    frees the inner `String` buffer via `___rust_dealloc(bufPtr, cap, 1)` when `cap > 0`,
    preserves `Block sePtr 24`, and reclaims the 24-byte `StringError` header into
    `ptsToUninit sePtr 24` so `drop_box_raw<dyn Error+Send+Sync>` can immediately free `sePtr`. -/
@[expose] def dropGlueStringErrorSpec {B : Type} (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (afterDealloc : B → Nat → B) (b : B)
    (sePtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (deallocStack : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := deallocStack
  pre := fun rb =>
    ⌜rb.x0 = sePtr ∧ cap < 2 ^ 64⌝ ∗
    StringErrorAt Block sePtr cap bufPtr bs maxReq ∗
    (if cap = 0 then emp else Heap b)
  post := fun _ _ =>
    ptsToUninit sePtr 24 ∗
    Block sePtr 24 ∗
    (if cap = 0 then emp else Heap (afterDealloc b cap))

#derive_abi_frames dropGlueStringErrorSpec

@[fn_spec "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3std"]
theorem drop_glue_string_error_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (afterDealloc : B → Nat → B) (b : B)
    (sePtr bufPtr : BitVec 64) (cap : Nat) (bs : List (BitVec 8)) (deallocStack : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom pl)
    (hVenDealloc : pl.veneerAt
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id 0x10 = none)
    (hNotUndefDealloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) = false)
    (hDealloc : 0 < cap →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        (rustDeallocPoolSpec Heap Block deallocStack afterDealloc b bufPtr cap 1)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNvXsf_NtNtCshlmZ2E5RoO1_5alloc5boxed7convertINtBK_3BoxDNtNtB4_5error5ErrorNtNtB4_6marker4SendNtB1Q_4SyncEL_EINtNtB4_7convert4FromNtNtBM_6string6StringE4from11StringErrorECsiKaSbYLw9fL_3stdAtom.id)
      ctx (dropGlueStringErrorSpec Heap Block afterDealloc b sePtr bufPtr cap bs deallocStack maxReq) := by
  let deallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 0
      pre := fun args => match args with
        | [.int .w64 p, .int .w64 sz, .int .w64 al] =>
            ⌜p = bufPtr ∧ sz = BitVec.ofNat 64 cap ∧ al = 1#64 ∧ 0 < cap ∧ cap < 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
            ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
            Block bufPtr cap ∗ Heap b
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ Heap (afterDealloc b cap) }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        0 < cap ∧ sym = 0 ∧ cc = ccId_gpr 3 0 ∧ spec = deallocV4
      callsInd := fun _ _ _ => False }
  have hDeallocFn : 0 < cap →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
        (V4CallSpec.toCallSpec (CallSig.c 3 0 deallocStack .sysv) deallocV4) := fun hpos =>
    fnSpecAt_v4_of_abiCallOk_c (nArgs := 3) (nRets := 0) (Nat.le_refl _)
      (fun _ => Entails.rfl)
      (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl)
      (AbiCallOk.of_exact_stack
        (spec :=
          { stackNeed := deallocStack
            pre := fun rb =>
              ⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = 1#64 ∧
                0 < cap ∧ cap < 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
              ptsTo bufPtr .full bs ∗
              ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
              Block bufPtr cap ∗ Heap b
            post := fun _ _ => Heap (afterDealloc b cap) })
        fun rb hsp => by
          refine Reaches.mono_pre (by sep_perm :
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp deallocStack ∗
              (⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = 1#64 ∧ 0 < cap ∧ cap < 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
                ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
                Block bufPtr cap ∗ Heap b)) ⊢
            (ctx ∗ regsOwn rb ∗ StackBelow rb.sp deallocStack ∗
              (⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = 1#64 ∧ 0 < cap ∧ cap < 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
                ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
                Block bufPtr cap ∗ Heap b))) ?_
          have hBupd :
              (⌜rb.x0 = bufPtr ∧ rb.x1 = BitVec.ofNat 64 cap ∧ rb.x2 = 1#64 ∧ 0 < cap ∧ cap < 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗
                ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗
                Block bufPtr cap ∗ Heap b) ⊢
              |==> (rustDeallocPoolSpec Heap Block deallocStack afterDealloc b bufPtr cap 1).pre rb := by
            refine pure_sepConj_elim_left fun ⟨hp, hsz, hal, _, hlt, hle⟩ => ?_
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length)) ∗
              (Block bufPtr cap ∗ Heap b)) ?_
            refine Entails.trans (sepConj_mono_left _ (reclaim_buf_bupd bufPtr cap bs hle (by omega)))
              (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
            dsimp only [rustDeallocPoolSpec]
            exact pure_sepConj_intro_left ⟨hp, hsz, hal, hpos, Or.inl rfl, hpos⟩ (by sep_perm)
          exact Reaches.bupd_in_pre
            (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp deallocStack)
            (by sep_perm) hBupd
            (Reaches.mono_pre (by sep_perm) ((hDealloc hpos) rb deallocStack hsp (Nat.le_refl _))))
  have hLower := IoV4.dropGlueStringError_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) deallocStack hCode hVenDealloc
    (fun spec ⟨hpos, _, _, hEq⟩ => by subst hEq; exact ⟨hNotUndefDealloc, hDeallocFn hpos⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x0] =>
            ⌜x0 = sePtr ∧ cap < 2 ^ 64⌝ ∗
            StringErrorAt Block sePtr cap bufPtr bs maxReq ∗
            (if cap = 0 then emp else Heap b)
        | _ => ⌜False⌝
      post := fun _ _ =>
        ptsToUninit sePtr 24 ∗ Block sePtr 24 ∗ (if cap = 0 then emp else Heap (afterDealloc b cap)) }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.dropGlueStringErrorAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1_0 deallocStack v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.dropGlueStringError_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args1 (fun x0 => ?_) args
      refine pure_sepConj_elim_left fun ⟨hx0, hcapLt⟩ => ?_; subst x0
      unfold StringErrorAt RustVecU8AtPtr RustVecAtPtr RustVecBufOwn
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜sePtr ≠ 0#64 ∧ sePtr.toNat % 8 = 0 ∧ sePtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
        ⌜sePtr ≠ 0#64 ∧ sePtr.toNat % 8 = 0 ∧ sePtr.toNat + 24 ≤ 2 ^ 64 ∧ bs.length = 1 * bs.length⌝ ∗
        ⌜bs.length ≤ 1 * cap ∧ 1 * cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63 ∧
          (0 < cap → bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
            bufPtr.toNat + 1 * cap ≤ 2 ^ 64)⌝ ∗
        ptsToU64 sePtr .full (BitVec.ofNat 64 cap) ∗
        ptsToU64 (sePtr + 8#64) .full bufPtr ∗
        ptsToU64 (sePtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (if 0 < cap then ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (1 * cap - bs.length) ∗ Block bufPtr (1 * cap) else ⌜bs = []⌝) ∗
        Block sePtr 24 ∗ (if cap = 0 then emp else Heap b)) ?_
      refine pure_sepConj_elim_left fun _ => pure_sepConj_elim_left fun _ =>
        pure_sepConj_elim_left fun ⟨hlenLe, _, _, _, _⟩ => ?_
      dsimp only [IoV4.dropGlueStringError_l2, wpFnTerm]
      wp_erased_enter
      refine wpOps_load_ptsToU64 (addr := sePtr) (v := BitVec.ofNat 64 cap) (dq := .full)
        Entails.rfl rfl ?_
      wp_erased_pure
      dsimp only [wpOps]
      by_cases hcap0 : cap = 0
      · subst hcap0
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]) ?_
        wp_erased_enter
        dsimp only [wpOps]
        refine wpTerm_ret_erased (A := arm64V4Arch) ?_
        simp only [Nat.lt_irrefl, ↓reduceIte, emp_sepConj, sepConj_emp]
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsToU64 sePtr .full (BitVec.ofNat 64 0) ∗ ptsToU64 (sePtr + 8#64) .full bufPtr ∗
            ptsToU64 (sePtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗ Block sePtr 24 ∗ ⌜bs = []⌝) ?_
        refine Entails.trans (sepConj_mono (reclaim_vec24_bupd sePtr _ bufPtr _)
          (Entails.trans (sepConj_elim_left _ _) (bupd_intro _))) ?_
        refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
        dsimp only [v4Spec]; simp only [↓reduceIte, sepConj_emp]; exact Entails.rfl
      · have hpos : 0 < cap := Nat.pos_of_ne_zero hcap0
        have hcapNe : BitVec.ofNat 64 cap ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcapLt] at this; omega
        have hcmp : (BitVec.ofNat 64 cap == 0#64) = false := beq_false_of_ne hcapNe
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmp) ?_
        wp_erased_enter
        wp_erased_pure
        refine wpOps_load_ptsToU64 (addr := sePtr + 8#64) (v := bufPtr) (dq := .full)
          (by sep_perm) rfl ?_
        wp_erased_pure
        dsimp only [wpOps]
        simp only [hpos, hcap0, ↓reduceIte, Nat.one_mul]
        refine wpTerm_tailCall_erased (A := arm64V4Arch)
          (spec := deallocV4)
          (F := ptsToU64 sePtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sePtr + 8#64) .full bufPtr ∗
            ptsToU64 (sePtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ Block sePtr 24)
          ⟨hpos, rfl, rfl, rfl⟩
          (by
            dsimp only [deallocV4, envGetList, envGet]
            change _ ⊢ (⌜bufPtr = bufPtr ∧ BitVec.ofNat 64 cap = BitVec.ofNat 64 cap ∧ 1#64 = 1#64 ∧
              0 < cap ∧ cap < 2 ^ 64 ∧ bs.length ≤ cap⌝ ∗ _) ∗ _
            exact Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, rfl, hpos, hcapLt, by omega⟩ Entails.rfl)))
          (fun rets' => by
            dsimp only [deallocV4, v4Spec]
            simp only [hcap0, ↓reduceIte]
            refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
            have hVecRec := reclaim_vec24_bupd sePtr (BitVec.ofNat 64 cap) bufPtr (BitVec.ofNat 64 bs.length)
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToU64 sePtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (sePtr + 8#64) .full bufPtr ∗
                ptsToU64 (sePtr + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗
              (Block sePtr 24 ∗ Heap (afterDealloc b cap))) ?_
            refine Entails.trans (sepConj_mono hVecRec (bupd_intro _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
            rw [emp_sepConj]; exact Entails.rfl)
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec cc1_0 deallocStack v4Spec)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

/-! ## 3. `std::io::error::Error::new::<&str>` (`216` B, `cc3_1`, `48` B frame) -/

/-- Pool-polymorphic contract for `std::io::error::Error::new::<&str>(kind, msgPtr, msgLen)`:
    allocates a `StringError` copy of `msgBs` (omitting the data buffer allocation when
    `msgBs.length = 0`), boxes it (`24` B, align `8`), allocates a `Custom` header (`40` B,
    align `8`) via `custom_owner_from_box`, and tags it (`+ 1`) via `Repr::new_custom`. -/
@[expose] def errorNewStrSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (kind : BitVec 8) (msgPtr : BitVec 64) (dqMsg : Dfrac) (msgBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  let b1 := if msgBs.length = 0 then b else ops.afterAlloc b msgBs.length
  let b2 := ops.afterAlloc b1 24
  let b3 := ops.afterAlloc b2 40
  { stackNeed := 48 + (80 + ops.allocStackNeed)
    pre := fun rb =>
      ⌜rb.x0.truncate 8 = kind ∧ rb.x1 = msgPtr ∧ rb.x2 = BitVec.ofNat 64 msgBs.length ∧
        msgBs.length ≤ maxReq ∧ maxReq ≤ 2 ^ 62 ∧
        msgPtr.toNat + msgBs.length ≤ 2 ^ 64 ∧
        (0 < msgBs.length → ops.CanAlloc b msgBs.length 1) ∧
        ops.CanAlloc b1 24 8 ∧ ops.CanAlloc b2 40 8⌝ ∗
      ptsTo msgPtr dqMsg msgBs ∗
      ops.Heap b
    post := fun _ rb' =>
      ∃ₛ (customPtr dataPtr bufPtr : BitVec 64),
        ⌜rb'.x0 = customPtr + 1#64⌝ ∗
        CustomHeaderAt customPtr dataPtr
          (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id)
          (pl.atomAddr rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom.id)
          (pl.atomAddr rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id)
          kind ∗
        StringErrorAt ops.Block dataPtr msgBs.length bufPtr msgBs maxReq ∗
        ops.Block customPtr 40 ∗
        ops.Heap b3 ∗
        ptsTo msgPtr dqMsg msgBs }

#derive_abi_frames errorNewStrSpec

theorem error_new_str_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (b : B)
    (kind : BitVec 8) (msgPtr : BitVec 64) (dqMsg : Dfrac) (msgBs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom pl)
    (hVen20 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x20 = none)
    (hVen2c : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x2c = none)
    (hVen40 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x40 = none)
    (hVen44 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x44 = none)
    (hVen50 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x50 = none)
    (hVen70 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x70 = none)
    (hVen80 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x80 = none)
    (hVen88 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x88 = none)
    (hVen94 : pl.veneerAt rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id 0x94 = none)
    (hNotUndefNoAlloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) = false)
    (hNotUndefAlloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) = false)
    (hNotUndefMemcpy : pl.isUndefWeakTarget (.sym "memcpy" false) = false)
    (hNotUndefOwner : pl.isUndefWeakTarget (.sym ioCustomOwnerFromBoxSym false) = false)
    (hNotUndefReprNew : pl.isUndefWeakTarget (.sym ioReprNewCustomSym false) = false)
    (hMemcpy : 0 < msgBs.length →
      AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dqMsg msgBs))
    (hOwner : ∀ (bCur : B) (dataPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr ioCustomOwnerFromBoxSym) ctx
        (customOwnerFromBoxSpec ops bCur kind dataPtr
          (pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id)))
    (hReprNew : ∀ (customPtr : BitVec 64),
      AbiCallOk onExit (pl.symAddr ioReprNewCustomSym) ctx (reprNewCustomSpec customPtr)) :
    AbiCallOk onExit
      (pl.atomAddr rINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3stdAtom.id)
      ctx (errorNewStrSpec ops b kind msgPtr dqMsg msgBs maxReq) := by
  let b1 := if msgBs.length = 0 then b else ops.afterAlloc b msgBs.length
  let b2 := ops.afterAlloc b1 24
  let b3 := ops.afterAlloc b2 40
  let vtableAddr := pl.atomAddr lanon_1699e6c0cf99637dfdb5a66151c647f0_789Atom.id
  let dropDynAddr := pl.atomAddr IoV4.dropBoxRawDynErrorAtom.id
  let dropCustAddr := pl.atomAddr IoV4.dropBoxRawCustomAtom.id
  let noAllocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args => match args with | [] => emp | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ }
  let allocV4 (bCur : B) (wantSz wantAl : Nat) : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args => match args with
        | [.int .w64 sz, .int .w64 al] =>
            ⌜sz = BitVec.ofNat 64 wantSz ∧ al = BitVec.ofNat 64 wantAl ∧
              1 ≤ wantSz ∧ wantSz ≤ 2 ^ 62 ∧ wantAl ≤ 16 ∧ wantAl ≤ wantSz ∧
              ops.CanAlloc bCur wantSz wantAl⌝ ∗
            ops.Heap bCur
        | _ => ⌜False⌝
      post := fun args rets => match args with
        | [.int .w64 sz, _] =>
            ∃ₛ ptr : BitVec 64,
              ⌜rets = [.int .w64 ptr] ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                ptr.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit ptr sz.toNat ∗ ops.Block ptr sz.toNat ∗ ops.Heap (ops.afterAlloc bCur sz.toNat)
        | _ => ⌜False⌝ }
  let memcpyV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args => match args with
        | [.int .w64 dst, .int .w64 src, .int .w64 len] =>
            ⌜msgBs.length = len.toNat ∧ dst.toNat + len.toNat ≤ 2 ^ 64 ∧ src.toNat + len.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst len.toNat ∗ ptsTo src dqMsg msgBs
        | _ => ⌜False⌝
      post := fun args rets => match args with
        | [.int .w64 dst, .int .w64 src, _] =>
            ⌜rets = [.int .w64 dst]⌝ ∗ ptsTo dst .full msgBs ∗ ptsTo src dqMsg msgBs
        | _ => ⌜False⌝ }
  let ownerV4 (dataPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args => match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
            ⌜x0.truncate 8 = kind ∧ x1 = dataPtr ∧ x2 = vtableAddr ∧ ops.CanAlloc b2 40 8⌝ ∗ ops.Heap b2
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ customPtr : BitVec 64,
          ⌜rets = [.int .w64 customPtr]⌝ ∗
          CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind ∗
          ops.Block customPtr 40 ∗ ops.Heap b3 }
  let reprNewV4 (customPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args => match args with
        | [.int .w64 x0] => ⌜x0 = customPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0⌝
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 (customPtr + 1#64)]⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym => if sym == 0 then vtableAddr else 0#64
      calls := fun sym cc spec =>
        (sym = 1 ∧ cc = ccId_gpr 0 0 ∧ spec = noAllocV4) ∨
        (∃ bCur wantSz wantAl, sym = 2 ∧ cc = ccId_gpr 2 1 ∧ spec = allocV4 bCur wantSz wantAl) ∨
        (0 < msgBs.length ∧ sym = 3 ∧ cc = ccId_gpr 3 1 ∧ spec = memcpyV4) ∨
        (∃ dataPtr, sym = 4 ∧ cc = ccId_gpr 3 1 ∧ spec = ownerV4 dataPtr) ∨
        (∃ customPtr, sym = 5 ∧ cc = ccId_gpr 1 1 ∧ spec = reprNewV4 customPtr)
      callsInd := fun _ _ _ => False }
  have hNoAllocFn : ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) noAllocV4) :=
    Entails.trans hOpsCtx (fnSpecAt_v4_of_abiCallOk_c (nArgs := 0) (nRets := 0) (Nat.le_refl 0)
      (fun _ => Entails.rfl) (fun _ _ => pure_intro rfl) ops.no_alloc_shim_ok)
  have hAllocFn : ∀ bCur wantSz wantAl, ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      (V4CallSpec.toCallSpec (CallSig.c 2 1 ops.allocStackNeed .sysv) (allocV4 bCur wantSz wantAl)) :=
    fun bCur wantSz wantAl =>
      Entails.trans hOpsCtx (fnSpecAt_v4_of_abiCallOk_c (nArgs := 2) (nRets := 1) (Nat.le_refl _)
        (fun rb => by
          change (⌜rb.x0 = BitVec.ofNat 64 wantSz ∧ rb.x1 = BitVec.ofNat 64 wantAl ∧
            1 ≤ wantSz ∧ wantSz ≤ 2 ^ 62 ∧ wantAl ≤ 16 ∧ wantAl ≤ wantSz ∧
            ops.CanAlloc bCur wantSz wantAl⌝ ∗
            ops.Heap bCur) ⊢ _
          dsimp only [rustAllocPoolSpec]
          refine pure_sepConj_elim_left fun ⟨hsz, hal, hpos, hszLe, halLe, hle, hcan⟩ => ?_
          have hszN : rb.x0.toNat = wantSz := by rw [hsz, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          have halN : rb.x1.toNat = wantAl := by rw [hal, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
          rw [hszN, halN]
          exact pure_sepConj_intro_left ⟨hpos, hszLe, halLe, hle, hcan⟩ Entails.rfl)
        (fun rb rb' => by
          change (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧
              rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb'.x0 rb.x0.toNat ∗
              ops.Block rb'.x0 rb.x0.toNat ∗ ops.Heap (ops.afterAlloc bCur rb.x0.toNat)) ⊢
            (∃ₛ ptr : BitVec 64,
              ⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 ptr] ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                ptr.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit ptr rb.x0.toNat ∗ ops.Block ptr rb.x0.toNat ∗ ops.Heap (ops.afterAlloc bCur rb.x0.toNat))
          refine pure_sepConj_elim_left fun ⟨hnz, hal16, huva, hnw⟩ => ?_
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
          exact pure_sepConj_intro_left ⟨rfl, hnz, hal16, huva, hnw⟩ Entails.rfl)
        (ops.rust_alloc_ok bCur))
  have hMemcpyFn : 0 < msgBs.length → ctx ⊢ FnSpecAt onExit (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) memcpyV4) := fun hpos =>
    fnSpecAt_v4_of_abiCallOk_c (nArgs := 3) (nRets := 1) (Nat.le_refl 0)
      (fun _ => Entails.rfl)
      (fun rb rb' => by
        change (ptsTo rb.x0 .full msgBs ∗ ptsTo rb.x1 dqMsg msgBs ∗ ⌜rb'.x0 = rb.x0⌝) ⊢
          (⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 rb.x0]⌝ ∗
            ptsTo rb.x0 .full msgBs ∗ ptsTo rb.x1 dqMsg msgBs)
        refine Entails.trans (by sep_perm : _ ⊢ ⌜rb'.x0 = rb.x0⌝ ∗ (ptsTo rb.x0 .full msgBs ∗ ptsTo rb.x1 dqMsg msgBs))
          (pure_sepConj_elim_left fun h => ?_)
        rw [h]; exact pure_sepConj_intro_left rfl Entails.rfl)
      (hMemcpy hpos)
  have hOwnerFn : ∀ dataPtr, ctx ⊢ FnSpecAt onExit (pl.symAddr ioCustomOwnerFromBoxSym)
      (V4CallSpec.toCallSpec (CallSig.c 3 1 (80 + ops.allocStackNeed) .sysv) (ownerV4 dataPtr)) :=
    fun dataPtr =>
      fnSpecAt_v4_of_abiCallOk_c (nArgs := 3) (nRets := 1) (Nat.le_refl _)
        (fun _ => Entails.rfl)
        (fun _ rb' => by
          change (CustomHeaderAt rb'.x0 dataPtr vtableAddr dropDynAddr dropCustAddr kind ∗
            ops.Block rb'.x0 40 ∗ ops.Heap b3) ⊢ _
          refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
          exact pure_sepConj_intro_left rfl Entails.rfl)
        (hOwner b2 dataPtr)
  have hReprNewFn : ∀ customPtr, ctx ⊢ FnSpecAt onExit (pl.symAddr ioReprNewCustomSym)
      (V4CallSpec.toCallSpec (CallSig.c 1 1 0 .sysv) (reprNewV4 customPtr)) :=
    fun customPtr =>
      fnSpecAt_v4_of_abiCallOk_c (nArgs := 1) (nRets := 1) (Nat.le_refl 0)
        (fun rb => by
          change (⌜rb.x0 = customPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0⌝ : SepProp) ⊢
            ⌜rb.x0 = customPtr⌝
          exact pure_elim fun h => pure_intro h.1)
        (fun _ rb' => by
          change (⌜rb'.x0 = customPtr + 1#64⌝ : SepProp) ⊢
            ⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 (customPtr + 1#64)]⌝
          exact pure_elim fun h => pure_intro (by rw [h]))
        (hReprNew customPtr)
  have hLower := IoV4.errorNewStr_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    0 ops.allocStackNeed 0 (80 + ops.allocStackNeed) hCode
    hVen20 hVen2c hVen40 hVen44 hVen50 hVen70 hVen80 hVen88 hVen94 rfl
    (fun spec h => by
      rcases h with ⟨_, _, rfl⟩ | ⟨_, _, _, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩
      · exact ⟨hNotUndefNoAlloc, hNoAllocFn⟩
      · cases h0
      · cases h0
      · cases h0
      · cases h0)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨bCur, wantSz, wantAl, _, _, rfl⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩
      · cases h0
      · exact ⟨hNotUndefAlloc, hAllocFn bCur wantSz wantAl⟩
      · cases h0
      · cases h0
      · cases h0)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨_, _, _, h0, _⟩ | ⟨hpos, _, _, rfl⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩
      · cases h0
      · cases h0
      · exact ⟨hNotUndefMemcpy, hMemcpyFn hpos⟩
      · cases h0
      · cases h0)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨_, _, _, h0, _⟩ | ⟨_, h0, _⟩ | ⟨dataPtr, _, _, rfl⟩ | ⟨_, h0, _⟩
      · cases h0
      · cases h0
      · cases h0
      · exact ⟨hNotUndefOwner, hOwnerFn dataPtr⟩
      · cases h0)
    (fun spec h => by
      rcases h with ⟨h0, _⟩ | ⟨_, _, _, h0, _⟩ | ⟨_, h0, _⟩ | ⟨_, h0, _⟩ | ⟨customPtr, _, _, rfl⟩
      · cases h0
      · cases h0
      · cases h0
      · cases h0
      · exact ⟨hNotUndefReprNew, hReprNewFn customPtr⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args => match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
            ⌜x0.truncate 8 = kind ∧ x1 = msgPtr ∧ x2 = BitVec.ofNat 64 msgBs.length ∧
              msgBs.length ≤ maxReq ∧ maxReq ≤ 2 ^ 62 ∧
              msgPtr.toNat + msgBs.length ≤ 2 ^ 64 ∧
              (0 < msgBs.length → ops.CanAlloc b msgBs.length 1) ∧
              ops.CanAlloc b1 24 8 ∧ ops.CanAlloc b2 40 8⌝ ∗
            ptsTo msgPtr dqMsg msgBs ∗ ops.Heap b
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ (customPtr dataPtr bufPtr : BitVec 64),
          ⌜rets = [.int .w64 (customPtr + 1#64)]⌝ ∗
          CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind ∗
          StringErrorAt ops.Block dataPtr msgBs.length bufPtr msgBs maxReq ∗
          ops.Block customPtr 40 ∗ ops.Heap b3 ∗ ptsTo msgPtr dqMsg msgBs }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.errorNewStrAtom.id) ctx
      (V4CallSpec.toAbiSpec cc3_1 (48 + Nat.max (Nat.max 0 ops.allocStackNeed) (Nat.max 0 (80 + ops.allocStackNeed))) v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.errorNewStr_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args3 (fun x0 x1 x2 => ?_) args
      refine pure_sepConj_elim_left fun ⟨hk, hx1, hx2, hlenReq, hmaxReq, hmsgNw, hcan1, hcan2, hcan3⟩ => ?_
      subst x1; subst x2
      have hlenLt : msgBs.length < 2 ^ 64 := by omega
      -- Shared continuation at block 3 (`+0058`): given `(bufPtr, dataPtr)` and `ops.Heap b2`,
      -- write the `StringError` header into `dataPtr`, call `custom_owner_from_box`, tail-call `Repr::new_custom`.
      have hJoin : ∀ (bufPtr dataPtr : BitVec 64) (hdataNz : dataPtr ≠ 0#64)
          (hdataAl16 : dataPtr.toNat % 16 = 0) (hdataNw : dataPtr.toNat + 24 ≤ 2 ^ 64),
          (ptsToUninit dataPtr 24 ∗ ops.Block dataPtr 24 ∗ ops.Heap b2 ∗
            RustVecU8BufOwn ops.Block msgBs.length bufPtr msgBs maxReq ∗ ptsTo msgPtr dqMsg msgBs) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx {} IoV4.errorNewStr_l2 ab
            (fun rets => |==> (emp ∗ v4Spec.post args rets))
            (fun rets => |==> (emp ∗ v4Spec.post args rets))
            (fun out _ => onExit out) 3
            [.int .w64 dataPtr, .int .w64 (BitVec.ofNat 64 msgBs.length),
             .int .w64 bufPtr, .int .w64 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0))] := by
        intro bufPtr dataPtr hdataNz hdataAl16 hdataNw
        wp_erased_enter
        wp_erased_pure
        rw [split_uninit_24 dataPtr]
        refine wpOps_store_uninit (w := .w64) (addr := dataPtr) (by sep_perm) rfl ?_
        wp_erased_pure
        refine wpOps_store_uninit (w := .w64) (addr := dataPtr + 8#64) (by sep_perm) rfl ?_
        wp_erased_pure
        refine wpOps_store_uninit (w := .w64) (addr := dataPtr + 16#64) (by sep_perm) rfl ?_
        wp_erased_pure
        have hk32 : (BitVec.zeroExtend 64 (0#32 ||| BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0)))).truncate 8 = kind := by
          rw [← hk]
          apply BitVec.eq_of_getElem_eq
          intro i hi
          simp [BitVec.zero_or, show i < 64 by omega]
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := ownerV4 dataPtr)
          (F := ptsTo dataPtr .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
            ptsTo (dataPtr + 8#64) .full (leBytes64 bufPtr) ∗
            ptsTo (dataPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
            ops.Block dataPtr 24 ∗ RustVecU8BufOwn ops.Block msgBs.length bufPtr msgBs maxReq ∗
            ptsTo msgPtr dqMsg msgBs)
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨dataPtr, rfl, rfl, rfl⟩))))
          (by
            dsimp only [ownerV4, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some, Val.encodeLE, Val.as64, arm64V4Arch, envCtx]
            simp only [BitVec.zero_or]
            change _ ⊢ _
            have hk8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 x0)))).truncate 8 = kind := by
              rw [← hk]
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_setWidth, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 32),
                Nat.mod_mod_of_dvd _ (by decide : 2 ^ 8 ∣ 2 ^ 64),
                Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
            exact Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hk8, trivial, rfl, hcan3⟩ Entails.rfl))) ?_
        intro rCust
        dsimp only [ownerV4]
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun customPtr => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hrCust => ?_)
        subst hrCust
        dsimp only [wpOps]
        have hCustPure :
            CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind ⊢
            ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind := by
          unfold CustomHeaderAt
          refine pure_sepConj_elim_left fun h =>
            pure_sepConj_intro_left h (pure_sepConj_intro_left h Entails.rfl)
        refine Entails.trans (by sep_perm : _ ⊢
          CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind ∗
          (ops.Block customPtr 40 ∗ ops.Heap b3 ∗
            ptsTo dataPtr .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
            ptsTo (dataPtr + 8#64) .full (leBytes64 bufPtr) ∗
            ptsTo (dataPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
            ops.Block dataPtr 24 ∗ RustVecU8BufOwn ops.Block msgBs.length bufPtr msgBs maxReq ∗
            ptsTo msgPtr dqMsg msgBs)) (Entails.trans (sepConj_mono_left _ hCustPure) ?_)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hcNz, hcAl8, _⟩ => ?_)
        have hStrErr :
            (ptsTo dataPtr .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
             ptsTo (dataPtr + 8#64) .full (leBytes64 bufPtr) ∗
             ptsTo (dataPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
             ops.Block dataPtr 24 ∗ RustVecU8BufOwn ops.Block msgBs.length bufPtr msgBs maxReq) ⊢
            StringErrorAt ops.Block dataPtr msgBs.length bufPtr msgBs maxReq := by
          unfold StringErrorAt RustVecU8AtPtr RustVecAtPtr RustVecU8BufOwn ptsToU64
          refine pure_sepConj_intro_left ⟨hdataNz, by omega, hdataNw⟩ ?_
          refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo dataPtr .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
             ptsTo (dataPtr + 8#64) .full (leBytes64 bufPtr) ∗
             ptsTo (dataPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
             RustVecBufOwn ops.Block 1 msgBs.length bufPtr msgBs maxReq) ∗ ops.Block dataPtr 24)
            (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hdataNz, by omega, hdataNw, by omega⟩ Entails.rfl))
        refine wpTerm_tailCall_erased (A := arm64V4Arch)
          (spec := reprNewV4 customPtr)
          (F := CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind ∗
            StringErrorAt ops.Block dataPtr msgBs.length bufPtr msgBs maxReq ∗
            ops.Block customPtr 40 ∗ ops.Heap b3 ∗ ptsTo msgPtr dqMsg msgBs)
          (Or.inr (Or.inr (Or.inr (Or.inr ⟨customPtr, rfl, rfl, rfl⟩))))
          (by
            change _ ⊢ (⌜customPtr = customPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0⌝) ∗ _
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsTo dataPtr .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
               ptsTo (dataPtr + 8#64) .full (leBytes64 bufPtr) ∗
               ptsTo (dataPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 msgBs.length)) ∗
               ops.Block dataPtr 24 ∗ RustVecU8BufOwn ops.Block msgBs.length bufPtr msgBs maxReq) ∗
              CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind ∗
              ops.Block customPtr 40 ∗ ops.Heap b3 ∗ ptsTo msgPtr dqMsg msgBs) ?_
            refine Entails.trans (sepConj_mono_left _ hStrErr) ?_
            exact pure_sepConj_intro_left ⟨rfl, hcNz, hcAl8⟩ (by sep_perm))
          (fun rets' => by
            dsimp only [reprNewV4, v4Spec]
            refine pure_sepConj_elim_left fun hret => ?_
            refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
            refine Entails.trans (sepConj_mono_right _ ?_) (bupd_intro _)
            refine Entails.trans ?_ (sepExists_intro _ customPtr)
            refine Entails.trans ?_ (sepExists_intro _ dataPtr)
            refine Entails.trans ?_ (sepExists_intro _ bufPtr)
            exact pure_sepConj_intro_left hret Entails.rfl)
      -- Entry block 0: branch on `msgBs.length == 0`
      dsimp only [IoV4.errorNewStr_l2, wpFnTerm]
      wp_erased_enter
      wp_erased_pure
      dsimp only [wpOps]
      by_cases hlen0 : msgBs.length = 0
      · have hnil : msgBs = [] := List.eq_nil_of_length_eq_zero hlen0
        have hb1 : b1 = b := by simp [b1, hlen0]
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [hlen0]; decide) ?_
        wp_erased_enter
        wp_erased_pure
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := noAllocV4)
          (F := ptsTo msgPtr dqMsg msgBs ∗ ops.Heap b)
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (Entails.of_eq (emp_sepConj _).symm) ?_
        intro r0
        dsimp only [noAllocV4]
        refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
        wp_erased_pure
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := allocV4 b1 24 8)
          (F := ptsTo msgPtr dqMsg msgBs)
          (Or.inr (Or.inl ⟨b1, 24, 8, rfl, rfl, rfl⟩))
          (by
            rw [hb1]
            change _ ⊢ (⌜24#64 = BitVec.ofNat 64 24 ∧ 8#64 = BitVec.ofNat 64 8 ∧
              1 ≤ 24 ∧ 24 ≤ 2 ^ 62 ∧ 8 ≤ 16 ∧ 8 ≤ 24 ∧
              ops.CanAlloc b 24 8⌝ ∗ ops.Heap b) ∗ ptsTo msgPtr dqMsg msgBs
            exact Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨rfl, rfl, by omega, by decide, by omega, by omega, by rw [← hb1]; exact hcan2⟩
                Entails.rfl))) ?_
        intro r1
        dsimp only [allocV4]
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun dataPtr => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hr1, hdNz, hdAl16, _, hdNw⟩ => ?_)
        subst hr1
        wp_erased_pure
        dsimp only [wpOps]
        have hcmp : (dataPtr != 0#64) = true := by simp [bne_iff_ne, hdNz]
        refine wpTerm_condBr_true_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmp) ?_
        have hBuf0 : emp ⊢ RustVecU8BufOwn ops.Block msgBs.length 1#64 msgBs maxReq := by
          unfold RustVecU8BufOwn RustVecBufOwn
          rw [hlen0]; simp only [Nat.mul_zero, Nat.lt_irrefl, ↓reduceIte]
          exact pure_sepConj_intro_left ⟨by omega, by omega, by decide, by decide, fun h => by cases h⟩
            (pure_intro hnil)
        have hJoin0 := hJoin 1#64 dataPtr hdNz hdAl16 hdNw
        simp only [envGetList, envGet, BitVec.zero_or]
        refine Entails.trans ?_ hJoin0
        change _ ⊢ _
        refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
        refine Entails.trans (sepConj_mono_left _ hBuf0) ?_
        sep_perm
      · have hpos : 0 < msgBs.length := Nat.pos_of_ne_zero hlen0
        have hlenNe : BitVec.ofNat 64 msgBs.length ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlenLt] at this
          exact hlen0 (by simpa using this)
        have hcmpLen : (BitVec.ofNat 64 msgBs.length == 0#64) = false := beq_false_of_ne hlenNe
        have hb1 : b1 = ops.afterAlloc b msgBs.length := by simp [b1, hlen0]
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmpLen) ?_
        wp_erased_enter
        wp_erased_pure
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := noAllocV4)
          (F := ptsTo msgPtr dqMsg msgBs ∗ ops.Heap b)
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (Entails.of_eq (emp_sepConj _).symm) ?_
        intro r0
        dsimp only [noAllocV4]
        refine pure_sepConj_elim_left fun hr0 => ?_; subst hr0
        wp_erased_pure
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := allocV4 b msgBs.length 1)
          (F := ptsTo msgPtr dqMsg msgBs)
          (Or.inr (Or.inl ⟨b, msgBs.length, 1, rfl, rfl, rfl⟩))
          (by
            dsimp only [allocV4, envGetList, envGet, List.map, evalCorePureOp, evalBinOp, argAt, Val.asInt]
            simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
              List.nil_append, List.reverse_nil, BitVec.zero_or]
            change _ ⊢ _
            exact Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨by simp, by simp, hpos, by omega, by omega, hpos, hcan1 hpos⟩
                Entails.rfl))) ?_
        intro r1
        dsimp only [allocV4]
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun bufPtr => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hr1, hbNz, hbAl16, hbUva, hbNw⟩ => ?_)
        subst hr1
        have hlenToNat : (BitVec.ofNat 64 msgBs.length).toNat = msgBs.length := by
          rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hlenLt
        have hbUva' : bufPtr.toNat + msgBs.length ≤ USER_VA_LIMIT := by
          simpa [evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, List.nil_append, List.reverse_nil,
            BitVec.zero_or, hlenToNat] using hbUva
        have hbNw' : bufPtr.toNat + msgBs.length ≤ 2 ^ 64 := by
          simpa [evalCorePureOp, evalBinOp, argAt, Val.asInt, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, List.nil_append, List.reverse_nil,
            BitVec.zero_or, hlenToNat] using hbNw
        simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
          List.nil_append, List.reverse_nil]
        wp_erased_pure
        dsimp only [wpOps]
        have hcmpBuf : (bufPtr == 0#64) = false := beq_false_of_ne hbNz
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmpBuf) ?_
        wp_erased_enter
        wp_erased_pure
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := memcpyV4)
          (F := ops.Block bufPtr msgBs.length ∗ ops.Heap (ops.afterAlloc b msgBs.length))
          (Or.inr (Or.inr (Or.inl ⟨hpos, rfl, rfl, rfl⟩)))
          (by
            simp only [envGetList, BitVec.zero_or]
            change _ ⊢ (⌜msgBs.length = (BitVec.ofNat 64 msgBs.length).toNat ∧
              bufPtr.toNat + (BitVec.ofNat 64 msgBs.length).toNat ≤ 2 ^ 64 ∧
              msgPtr.toNat + (BitVec.ofNat 64 msgBs.length).toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit bufPtr (BitVec.ofNat 64 msgBs.length).toNat ∗ ptsTo msgPtr dqMsg msgBs) ∗ _
            rw [hlenToNat]
            exact Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hbNw', hmsgNw⟩ Entails.rfl))) ?_
        intro rMc
        dsimp only [memcpyV4]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hrMc => ?_)
        subst hrMc
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := noAllocV4)
          (F := ptsTo bufPtr .full msgBs ∗ ptsTo msgPtr dqMsg msgBs ∗
            ops.Block bufPtr msgBs.length ∗ ops.Heap (ops.afterAlloc b msgBs.length))
          (Or.inl ⟨rfl, rfl, rfl⟩)
          (by
            dsimp only [noAllocV4, envGetList, List.map]
            simp only [BitVec.zero_or]
            change _ ⊢ emp ∗ _
            sep_perm) ?_
        intro r2
        dsimp only [noAllocV4]
        refine pure_sepConj_elim_left fun hr2 => ?_; subst hr2
        wp_erased_pure
        refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := allocV4 b1 24 8)
          (F := ptsTo bufPtr .full msgBs ∗ ptsTo msgPtr dqMsg msgBs ∗ ops.Block bufPtr msgBs.length)
          (Or.inr (Or.inl ⟨b1, 24, 8, rfl, rfl, rfl⟩))
          (by
            rw [← hb1]
            change _ ⊢ (⌜24#64 = BitVec.ofNat 64 24 ∧ 8#64 = BitVec.ofNat 64 8 ∧
              1 ≤ 24 ∧ 24 ≤ 2 ^ 62 ∧ 8 ≤ 16 ∧ 8 ≤ 24 ∧
              ops.CanAlloc b1 24 8⌝ ∗ ops.Heap b1) ∗ _
            exact Entails.trans (by sep_perm)
              (sepConj_mono_left _ (pure_sepConj_intro_left
                ⟨rfl, rfl, by omega, by decide, by omega, by omega, hcan2⟩
                Entails.rfl))) ?_
        intro r3
        dsimp only [allocV4]
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun dataPtr => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hr3, hdNz, hdAl16, _, hdNw⟩ => ?_)
        subst hr3
        wp_erased_pure
        dsimp only [wpOps]
        have hcmpData : (dataPtr == 0#64) = false := beq_false_of_ne hdNz
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmpData) ?_
        have hBufPos :
            (ptsTo bufPtr .full msgBs ∗ ops.Block bufPtr msgBs.length) ⊢
            RustVecU8BufOwn ops.Block msgBs.length bufPtr msgBs maxReq := by
          unfold RustVecU8BufOwn RustVecBufOwn
          simp only [Nat.one_mul, hpos, ↓reduceIte, Nat.sub_self, ptsToUninit_zero]
          have hlt63 : bufPtr.toNat < 2 ^ 63 := by
            have : USER_VA_LIMIT < 2 ^ 63 := by decide
            omega
          exact pure_sepConj_intro_left
            ⟨Nat.le_refl _, hlenReq, hbNz, hlt63, fun _ => ⟨hbAl16, hbUva', hbNw'⟩⟩ (by sep_perm)
        simp only [envGetList, envGet, BitVec.zero_or]
        refine Entails.trans ?_ (hJoin bufPtr dataPtr hdNz hdAl16 hdNw)
        change _ ⊢ _
        refine Entails.trans (by sep_perm : _ ⊢
          (ptsTo bufPtr .full msgBs ∗ ops.Block bufPtr msgBs.length) ∗
          ptsToUninit dataPtr 24 ∗ ops.Block dataPtr 24 ∗ ops.Heap b2 ∗ ptsTo msgPtr dqMsg msgBs) ?_
        refine Entails.trans (sepConj_mono_left _ hBufPos) ?_
        sep_perm
  exact AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec cc3_1
      (48 + Nat.max (Nat.max 0 ops.allocStackNeed) (Nat.max 0 (80 + ops.allocStackNeed))) v4Spec)
    (by
      dsimp only [V4CallSpec.toAbiSpec, errorNewStrSpec]
      have h1 : Nat.max 0 ops.allocStackNeed = ops.allocStackNeed := Nat.zero_max _
      have h2 : Nat.max 0 (80 + ops.allocStackNeed) = 80 + ops.allocStackNeed := Nat.zero_max _
      have h3 : Nat.max ops.allocStackNeed (80 + ops.allocStackNeed) = 80 + ops.allocStackNeed :=
        Nat.max_eq_right (by omega)
      rw [h1, h2, h3]; exact Nat.le_refl _)
    (fun _ => Entails.rfl)
    (fun _ rb' => by
      change (∃ₛ customPtr dataPtr bufPtr : BitVec 64,
        ⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 (customPtr + 1#64)]⌝ ∗
        CustomHeaderAt customPtr dataPtr vtableAddr dropDynAddr dropCustAddr kind ∗
        StringErrorAt ops.Block dataPtr msgBs.length bufPtr msgBs maxReq ∗
        ops.Block customPtr 40 ∗ ops.Heap b3 ∗ ptsTo msgPtr dqMsg msgBs) ⊢ _
      refine sepExists_elim fun customPtr => sepExists_elim fun dataPtr => sepExists_elim fun bufPtr =>
        pure_sepConj_elim_left fun hret => ?_
      have hEq : rb'.x0 = customPtr + 1#64 := by simpa using hret
      refine Entails.trans ?_ (sepExists_intro _ customPtr)
      refine Entails.trans ?_ (sepExists_intro _ dataPtr)
      refine Entails.trans ?_ (sepExists_intro _ bufPtr)
      exact pure_sepConj_intro_left hEq Entails.rfl)
    hOk

#derive_fn_specs sym "_RINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3std"
  from error_new_str_atom_ok as error_new_str_sym_ok

/-! ## 4. `libstd` `drop_glue<io::Error>` (`80` B, `cc1_0`, by-ptr `x0`) -/

/-- Contract for `libstd`'s by-pointer `drop_glue<io::Error>(errPtr)`:
    handles all 4 `IoErrorRepr` variants; for tag-1 `Custom`, invokes `CustomOwner::drop` on a
    stack-copied `CustomOwner(customPtr)`; for tags `0`/`2`/`3`, returns immediately. -/
@[expose] def stdDropGlueIoErrorSpec (errPtr : BitVec 64) (repr : IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat) : AbiSpec where
  stackNeed := 32 + ownerDropStack
  pre := fun rb =>
    ⌜rb.x0 = errPtr⌝ ∗ RustIoErrorAt errPtr repr customRes
  post := fun _ _ =>
    ⌜errPtr.toNat % 8 = 0 ∧ errPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗
    ptsToU64 errPtr .full repr.word ∗
    match repr with
    | .simpleMessage msgPtr kind =>
        ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64 ∧ msgPtr.toNat + 17 ≤ 2 ^ 64⌝ ∗
        ptsToU8 (msgPtr + 16#64) .discarded kind
    | .custom _ _ => customPost
    | .os _ => emp
    | .simple _ => emp

#derive_abi_frames stdDropGlueIoErrorSpec

private theorem ioErrorRepr_word_tag (repr : IoErrorRepr) :
    match repr with
    | .simpleMessage msgPtr _ => msgPtr &&& 3#64 = 0#64 → repr.word &&& 3#64 = 0#64
    | .custom customPtr _ => customPtr.toNat % 8 = 0 → repr.word &&& 3#64 = 1#64 ∧ repr.word - 1#64 = customPtr
    | .os _ => repr.word &&& 3#64 = 2#64
    | .simple _ => repr.word &&& 3#64 = 3#64 := by
  cases repr with
  | simpleMessage msgPtr kind => intro h; exact h
  | custom customPtr kind =>
      intro hal
      refine ⟨?_, by simp only [IoErrorRepr.word]; bv_omega⟩
      apply BitVec.eq_of_toNat_eq
      simp only [IoErrorRepr.word, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat]
      have h1 : (customPtr.toNat + 1) % 2 ^ 64 = customPtr.toNat + 1 := by
        have hlt := customPtr.isLt; omega
      have h3 : (3 : Nat) % 2 ^ 64 = 3 := by decide
      rw [h1, h3, show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
  | os code =>
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [IoErrorRepr.word, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
      by_cases h2 : i < 2
      · have hlt : i = 0 ∨ i = 1 := by omega
        rcases hlt with rfl | rfl <;> simp
      · have h3f : (3#64)[i] = false := by
          simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
          exact Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega)
        have h2f : (2#64)[i] = false := by
          simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
          exact Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega)
        simp [h3f, h2f]
  | simple kind =>
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [IoErrorRepr.word, BitVec.getElem_and, BitVec.getElem_or, BitVec.getElem_shiftLeft]
      by_cases h2 : i < 2
      · have hlt : i = 0 ∨ i = 1 := by omega
        rcases hlt with rfl | rfl <;> simp
      · have h3f : (3#64)[i] = false := by
          simp only [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
          exact Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 2 ≤ i); omega)
        simp [h3f]

theorem std_drop_glue_io_error_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (errPtr : BitVec 64) (repr : IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom pl)
    (hVenDrop : pl.veneerAt
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom.id 0x40 = none)
    (hNotUndefDrop : pl.isUndefWeakTarget (.sym ioCustomOwnerDropSym false) = false)
    (hOwnerDrop : ∀ (customPtr : BitVec 64) (kind : BitVec 8),
      repr = .custom customPtr kind →
      ∀ (slotPtr : BitVec 64),
        AbiCallOk onExit (pl.symAddr ioCustomOwnerDropSym) ctx
          { stackNeed := ownerDropStack
            pre := fun rb =>
              ⌜rb.x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
            post := fun _ _ => ptsToU64 slotPtr .full customPtr ∗ customPost }) :
    AbiCallOk onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3stdAtom.id)
      ctx (stdDropGlueIoErrorSpec errPtr repr customRes customPost ownerDropStack) := by
  let ownerV4 (customPtr : BitVec 64) (kind : BitVec 8) (slotPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x0] =>
            ⌜x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
            ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ ptsToU64 slotPtr .full customPtr ∗ customPost }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        ∃ customPtr kind slotPtr,
          repr = .custom customPtr kind ∧ sym = 0 ∧ cc = ccId_gpr 1 0 ∧
          spec = ownerV4 customPtr kind slotPtr
      callsInd := fun _ _ _ => False }
  have hOwnerFn : ∀ customPtr kind slotPtr, repr = .custom customPtr kind →
      ctx ⊢ FnSpecAt onExit (pl.symAddr ioCustomOwnerDropSym)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 ownerDropStack .sysv) (ownerV4 customPtr kind slotPtr)) :=
    fun customPtr kind slotPtr hEq =>
      fnSpecAt_v4_of_abiCallOk_c (nArgs := 1) (nRets := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl)
        (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl)
        (hOwnerDrop customPtr kind hEq slotPtr)
  have hLower := IoV4.dropGlueIoError_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) ownerDropStack hCode hVenDrop
    (fun spec ⟨customPtr, kind, slotPtr, hEq, _, _, hSp⟩ => by
      subst hSp; exact ⟨hNotUndefDrop, hOwnerFn customPtr kind slotPtr hEq⟩)
  let postP : SepProp := (stdDropGlueIoErrorSpec errPtr repr customRes customPost ownerDropStack).post default default
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x0] => ⌜x0 = errPtr⌝ ∗ RustIoErrorAt errPtr repr customRes
        | _ => ⌜False⌝
      post := fun _ _ => postP }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.dropGlueIoErrorAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1_0 (32 + ownerDropStack) v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      refine v4_pre_args1_r (fun x0 => ?_) args
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hx0 => ?_)
      subst x0
      have hAllocaEq : allocaRes IoV4.dropGlueIoError_l2.allocas ab =
          (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) := by
        change (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) = _
        rw [sepConj_emp]
      rw [hAllocaEq]
      have hCase : ∀ (r : IoErrorRepr), repr = r →
          (RustIoErrorAt errPtr r customRes ∗
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16)) ⊢
          wpFnTerm arm64V4Arch .erased envCtx {} IoV4.dropGlueIoError_l2 ab
            (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ v4Spec.post args rets))
            (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ v4Spec.post args rets))
            (fun out _ => onExit out) [.int .w64 errPtr] := by
        intro r hr
        unfold RustIoErrorAt
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hErrBnd => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hAbNw => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) ?_
        dsimp only [IoV4.dropGlueIoError_l2, wpFnTerm]
        wp_erased_enter
        refine wpOps_load_ptsToU64 (addr := errPtr) (v := r.word) (dq := .full)
          Entails.rfl rfl ?_
        wp_erased_pure
        dsimp only [wpOps]
        cases r with
        | simpleMessage msgPtr kind =>
            dsimp only
            refine Entails.trans (by sep_perm :
              ptsToU64 errPtr .full (IoErrorRepr.simpleMessage msgPtr kind).word ∗
                ((⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64 ∧ msgPtr.toNat + 17 ≤ 2 ^ 64⌝ ∗
                  ptsToU8 (msgPtr + 16#64) .discarded kind) ∗ ptsToUninit (ab 0) 16) ⊢
              ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64 ∧ msgPtr.toNat + 17 ≤ 2 ^ 64⌝ ∗
                (ptsToU64 errPtr .full (IoErrorRepr.simpleMessage msgPtr kind).word ∗
                  ptsToU8 (msgPtr + 16#64) .discarded kind ∗ ptsToUninit (ab 0) 16))
              (pure_sepConj_elim_left fun hmsg => ?_)
            have htag : (IoErrorRepr.simpleMessage msgPtr kind).word &&& 3#64 = 0#64 := hmsg.2.1
            refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
            wp_erased_enter; dsimp only [wpOps]
            refine wpTerm_ret_erased (A := arm64V4Arch) ?_
            refine Entails.trans ?_ (bupd_intro _)
            dsimp only [v4Spec, postP, stdDropGlueIoErrorSpec]; rw [hr]
            exact Entails.trans (by sep_perm)
              (sepConj_mono (pure_sepConj_intro_left hAbNw Entails.rfl)
                (pure_sepConj_intro_left hErrBnd
                  (sepConj_mono_right _ (pure_sepConj_intro_left hmsg Entails.rfl))))
        | os code =>
            dsimp only
            have htag : (IoErrorRepr.os code).word &&& 3#64 = 2#64 := ioErrorRepr_word_tag (.os code)
            refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
            wp_erased_enter; dsimp only [wpOps]
            refine wpTerm_ret_erased (A := arm64V4Arch) ?_
            refine Entails.trans ?_ (bupd_intro _)
            dsimp only [v4Spec, postP, stdDropGlueIoErrorSpec]; rw [hr]; dsimp only
            exact Entails.trans (by sep_perm)
              (sepConj_mono (pure_sepConj_intro_left hAbNw Entails.rfl)
                (pure_sepConj_intro_left hErrBnd (by sep_perm)))
        | simple kind =>
            dsimp only
            have htag : (IoErrorRepr.simple kind).word &&& 3#64 = 3#64 := ioErrorRepr_word_tag (.simple kind)
            refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
            wp_erased_enter; dsimp only [wpOps]
            refine wpTerm_ret_erased (A := arm64V4Arch) ?_
            refine Entails.trans ?_ (bupd_intro _)
            dsimp only [v4Spec, postP, stdDropGlueIoErrorSpec]; rw [hr]; dsimp only
            exact Entails.trans (by sep_perm)
              (sepConj_mono (pure_sepConj_intro_left hAbNw Entails.rfl)
                (pure_sepConj_intro_left hErrBnd (by sep_perm)))
        | custom customPtr kind =>
            dsimp only
            refine Entails.trans (by sep_perm :
              ptsToU64 errPtr .full (IoErrorRepr.custom customPtr kind).word ∗
                ((⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
                  customRes customPtr kind) ∗ ptsToUninit (ab 0) 16) ⊢
              ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
                (ptsToU64 errPtr .full (IoErrorRepr.custom customPtr kind).word ∗
                  customRes customPtr kind ∗ ptsToUninit (ab 0) 16))
              (pure_sepConj_elim_left fun ⟨hcNz, hcAl8, hcNw⟩ => ?_)
            have ⟨htag, hsub⟩ := ioErrorRepr_word_tag (.custom customPtr kind) hcAl8
            refine wpTerm_condBr_false_erased (A := arm64V4Arch)
              (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
            wp_erased_enter
            wp_erased_pure
            have hSplit16 : ptsToUninit (ab 0) 16 =
                (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 7 ∗ ptsToUninit (ab 0 + 8#64) 8) := by
              have s1 := ptsToUninit_add (addr := ab 0) (m := 1) (n := 15) (by decide)
              have s2 := ptsToUninit_add (addr := ab 0 + 1#64) (m := 7) (n := 8) (by decide)
              have h8 : (ab 0 + 1#64) + 7#64 = ab 0 + 8#64 := by bv_omega
              rw [s1, s2, h8]
            rw [hSplit16]
            refine wpOps_store_uninit (w := .w64) (addr := ab 0 + 8#64) (by sep_perm) rfl ?_
            wp_erased_pure
            refine wpOps_store_uninit (w := .w8) (addr := ab 0) (by sep_perm) rfl ?_
            refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _
              (spec := ownerV4 customPtr kind (ab 0 + 8#64))
              (F := ptsTo (ab 0) .full [3#8] ∗ ptsToUninit (ab 0 + 1#64) 7 ∗
                ptsToU64 errPtr .full (IoErrorRepr.custom customPtr kind).word)
              ⟨customPtr, kind, ab 0 + 8#64, hr, rfl, rfl, rfl⟩
              (by
                dsimp only [ownerV4, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                  List.getElem?_cons_succ, Option.getD_some, Val.encodeLE, Val.as64]
                rw [hsub]
                change _ ⊢ (⌜ab 0 + 8#64 = ab 0 + 8#64 ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧
                  customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToU64 (ab 0 + 8#64) .full customPtr ∗
                  customRes customPtr kind) ∗ _
                rw [ptsToU64]
                exact Entails.trans (by sep_perm)
                  (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hcNz, hcAl8, hcNw⟩ Entails.rfl))) ?_
            intro r0
            dsimp only [ownerV4]
            refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
            dsimp only [wpOps]
            refine wpTerm_ret_erased (A := arm64V4Arch) ?_
            have hRec0 : ptsTo (ab 0) .full [3#8] ⊢ |==> ptsToUninit (ab 0) 1 := by
              simpa using ptsTo_uninit_of_full (ab 0) [3#8]
            have hRec8 : ptsToU64 (ab 0 + 8#64) .full customPtr ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := by
              simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (ab 0 + 8#64) (leBytes64 customPtr)
            refine Entails.trans (by sep_perm : _ ⊢
              ptsTo (ab 0) .full [3#8] ∗ ptsToU64 (ab 0 + 8#64) .full customPtr ∗
              (ptsToUninit (ab 0 + 1#64) 7 ∗ ptsToU64 errPtr .full (IoErrorRepr.custom customPtr kind).word ∗ customPost)) ?_
            refine Entails.trans (sepConj_mono hRec0 (sepConj_mono hRec8 (bupd_intro _))) ?_
            refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
              (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
            dsimp only [v4Spec, postP, stdDropGlueIoErrorSpec]; rw [hr]; dsimp only
            refine Entails.trans (by sep_perm : _ ⊢
              (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 7 ∗ ptsToUninit (ab 0 + 8#64) 8) ∗
              (ptsToU64 errPtr .full (IoErrorRepr.custom customPtr kind).word ∗ customPost)) ?_
            exact sepConj_mono (pure_sepConj_intro_left hAbNw Entails.rfl)
              (pure_sepConj_intro_left hErrBnd Entails.rfl)
      exact hCase repr rfl
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec cc1_0 (32 + ownerDropStack) v4Spec)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

#derive_fn_specs sym "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueNtNtNtB4_2io5error5ErrorECsiKaSbYLw9fL_3std"
  from std_drop_glue_io_error_atom_ok as std_drop_glue_io_error_sym_ok

/-! ## 5. `libstd` `drop_glue<Result<(), io::Error>>` (`76` B, `cc1_0`, by-value `x0`) -/

/-- Contract for `libstd`'s by-value `drop_glue<Result<(), io::Error>>(word)`:
    `none` (`Ok(())`, `x0 = 0#64`) and non-custom `Err(repr)` return immediately;
    `some (.custom customPtr kind)` invokes `CustomOwner::drop`. -/
@[expose] def stdDropGlueResultIoErrorSpec (res : Option IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat) : AbiSpec where
  stackNeed := 32 + ownerDropStack
  pre := fun rb =>
    match res with
    | none => ⌜rb.x0 = 0#64⌝
    | some repr =>
        ⌜rb.x0 = repr.word⌝ ∗
        match repr with
        | .simpleMessage msgPtr _ => ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64⌝
        | .custom customPtr kind =>
            ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
            customRes customPtr kind
        | .os _ => emp
        | .simple _ => emp
  post := fun _ _ =>
    match res with
    | some (.custom _ _) => customPost
    | _ => emp

#derive_abi_frames stdDropGlueResultIoErrorSpec

theorem std_drop_glue_result_io_error_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (res : Option IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp) (customPost : SepProp)
    (ownerDropStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom pl)
    (hVenDrop : pl.veneerAt
      rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id 0x3c = none)
    (hNotUndefDrop : pl.isUndefWeakTarget (.sym ioCustomOwnerDropSym false) = false)
    (hOwnerDrop : ∀ (customPtr : BitVec 64) (kind : BitVec 8),
      res = some (.custom customPtr kind) →
      ∀ (slotPtr : BitVec 64),
        AbiCallOk onExit (pl.symAddr ioCustomOwnerDropSym) ctx
          { stackNeed := ownerDropStack
            pre := fun rb =>
              ⌜rb.x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
            post := fun _ _ => ptsToU64 slotPtr .full customPtr ∗ customPost }) :
    AbiCallOk onExit
      (pl.atomAddr rINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3stdAtom.id)
      ctx (stdDropGlueResultIoErrorSpec res customRes customPost ownerDropStack) := by
  let ownerV4 (customPtr : BitVec 64) (kind : BitVec 8) (slotPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x0] =>
            ⌜x0 = slotPtr ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
            ptsToU64 slotPtr .full customPtr ∗ customRes customPtr kind
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ ptsToU64 slotPtr .full customPtr ∗ customPost }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        ∃ customPtr kind slotPtr,
          res = some (.custom customPtr kind) ∧ sym = 0 ∧ cc = ccId_gpr 1 0 ∧
          spec = ownerV4 customPtr kind slotPtr
      callsInd := fun _ _ _ => False }
  have hOwnerFn : ∀ customPtr kind slotPtr, res = some (.custom customPtr kind) →
      ctx ⊢ FnSpecAt onExit (pl.symAddr ioCustomOwnerDropSym)
        (V4CallSpec.toCallSpec (CallSig.c 1 0 ownerDropStack .sysv) (ownerV4 customPtr kind slotPtr)) :=
    fun customPtr kind slotPtr hEq =>
      fnSpecAt_v4_of_abiCallOk_c (nArgs := 1) (nRets := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl)
        (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl)
        (hOwnerDrop customPtr kind hEq slotPtr)
  have hLower := IoV4.dropGlueResultIoError_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx)
    (envCtx := envCtx) ownerDropStack hCode hVenDrop
    (fun spec ⟨customPtr, kind, slotPtr, hEq, _, _, hSp⟩ => by
      subst hSp; exact ⟨hNotUndefDrop, hOwnerFn customPtr kind slotPtr hEq⟩)
  let preP (x0 : BitVec 64) : SepProp :=
    (stdDropGlueResultIoErrorSpec res customRes customPost ownerDropStack).pre
      { (default : MachineRegs) with x0 := x0 }
  let postP : SepProp :=
    (stdDropGlueResultIoErrorSpec res customRes customPost ownerDropStack).post default default
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with | [.int .w64 x0] => preP x0 | _ => ⌜False⌝
      post := fun _ _ => postP }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.dropGlueResultIoErrorAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1_0 (32 + ownerDropStack) v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      refine v4_pre_args1_r (fun x0 => ?_) args
      have hAllocaEq : allocaRes IoV4.dropGlueResultIoError_l2.allocas ab =
          (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) := by
        change (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16 ∗ emp) = _
        rw [sepConj_emp]
      rw [hAllocaEq]
      have hCase : ∀ (r : Option IoErrorRepr), res = r →
          ((stdDropGlueResultIoErrorSpec r customRes customPost ownerDropStack).pre
              { (default : MachineRegs) with x0 := x0 } ∗
            (⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16)) ⊢
          wpFnTerm arm64V4Arch .erased envCtx {} IoV4.dropGlueResultIoError_l2 ab
            (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ v4Spec.post args rets))
            (fun rets => |==> ((⌜(ab 0).toNat + 16 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 16) ∗ v4Spec.post args rets))
            (fun out _ => onExit out) [.int .w64 x0] := by
        intro r hr
        cases r with
        | none =>
            dsimp only [stdDropGlueResultIoErrorSpec]
            refine pure_sepConj_elim_left fun hx0 => pure_sepConj_elim_left fun hAbNw => ?_
            subst x0
            dsimp only [IoV4.dropGlueResultIoError_l2, wpFnTerm]
            wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
            refine wpTerm_condBr_true_erased (A := arm64V4Arch)
              (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]) ?_
            wp_erased_enter; dsimp only [wpOps]
            refine wpTerm_ret_erased (A := arm64V4Arch) ?_
            refine Entails.trans ?_ (bupd_intro _)
            dsimp only [v4Spec, postP, stdDropGlueResultIoErrorSpec]; rw [hr, sepConj_emp]
            exact pure_sepConj_intro_left hAbNw Entails.rfl
        | some repr =>
            dsimp only [stdDropGlueResultIoErrorSpec]
            refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hx0 => ?_)
            refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
            refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hAbNw => ?_)
            subst x0
            dsimp only [IoV4.dropGlueResultIoError_l2, wpFnTerm]
            wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
            cases repr with
            | simpleMessage msgPtr kind =>
                dsimp only
                refine Entails.trans (by sep_perm : ptsToUninit (ab 0) 16 ∗ ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64⌝ ⊢
                  ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64⌝ ∗ ptsToUninit (ab 0) 16)
                  (pure_sepConj_elim_left fun ⟨hnz, htag⟩ => ?_)
                have hcmp0 : (msgPtr == 0#64) = false := beq_false_of_ne hnz
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt, IoErrorRepr.word]; exact hcmp0) ?_
                wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt, IoErrorRepr.word]; rw [htag]; decide) ?_
                wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
                refine wpTerm_condBr_true_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt, IoErrorRepr.word]; rw [htag]; decide) ?_
                wp_erased_enter; dsimp only [wpOps]
                refine wpTerm_ret_erased (A := arm64V4Arch) ?_
                refine Entails.trans ?_ (bupd_intro _)
                dsimp only [v4Spec, postP, stdDropGlueResultIoErrorSpec]; rw [hr, sepConj_emp]
                exact pure_sepConj_intro_left hAbNw Entails.rfl
            | os code =>
                dsimp only
                rw [sepConj_emp]
                have htag : (IoErrorRepr.os code).word &&& 3#64 = 2#64 := ioErrorRepr_word_tag (.os code)
                have hnz : (IoErrorRepr.os code).word ≠ 0#64 := by intro h; rw [h] at htag; revert htag; decide
                have hcmp0 : ((IoErrorRepr.os code).word == 0#64) = false := beq_false_of_ne hnz
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmp0) ?_
                wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
                refine wpTerm_condBr_true_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
                wp_erased_enter; dsimp only [wpOps]
                refine wpTerm_ret_erased (A := arm64V4Arch) ?_
                refine Entails.trans ?_ (bupd_intro _)
                dsimp only [v4Spec, postP, stdDropGlueResultIoErrorSpec]; rw [hr, sepConj_emp]
                exact pure_sepConj_intro_left hAbNw Entails.rfl
            | simple kind =>
                dsimp only
                rw [sepConj_emp]
                have htag : (IoErrorRepr.simple kind).word &&& 3#64 = 3#64 := ioErrorRepr_word_tag (.simple kind)
                have hnz : (IoErrorRepr.simple kind).word ≠ 0#64 := by intro h; rw [h] at htag; revert htag; decide
                have hcmp0 : ((IoErrorRepr.simple kind).word == 0#64) = false := beq_false_of_ne hnz
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmp0) ?_
                wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
                refine wpTerm_condBr_true_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
                wp_erased_enter; dsimp only [wpOps]
                refine wpTerm_ret_erased (A := arm64V4Arch) ?_
                refine Entails.trans ?_ (bupd_intro _)
                dsimp only [v4Spec, postP, stdDropGlueResultIoErrorSpec]; rw [hr, sepConj_emp]
                exact pure_sepConj_intro_left hAbNw Entails.rfl
            | custom customPtr kind =>
                dsimp only
                refine Entails.trans (by sep_perm :
                  ptsToUninit (ab 0) 16 ∗
                    (⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
                      customRes customPtr kind) ⊢
                  ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
                    (ptsToUninit (ab 0) 16 ∗ customRes customPtr kind))
                  (pure_sepConj_elim_left fun ⟨hcNz, hcAl8, hcNw⟩ => ?_)
                have ⟨htag, hsub⟩ := ioErrorRepr_word_tag (.custom customPtr kind) hcAl8
                have hnz : (IoErrorRepr.custom customPtr kind).word ≠ 0#64 := by
                  intro h; rw [h] at htag; revert htag; decide
                have hcmp0 : ((IoErrorRepr.custom customPtr kind).word == 0#64) = false := beq_false_of_ne hnz
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmp0) ?_
                wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
                wp_erased_enter; wp_erased_pure; dsimp only [wpOps]
                refine wpTerm_condBr_false_erased (A := arm64V4Arch)
                  (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; rw [htag]; decide) ?_
                wp_erased_enter; wp_erased_pure
                have hSplit16 : ptsToUninit (ab 0) 16 =
                    (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 7 ∗ ptsToUninit (ab 0 + 8#64) 8) := by
                  have s1 := ptsToUninit_add (addr := ab 0) (m := 1) (n := 15) (by decide)
                  have s2 := ptsToUninit_add (addr := ab 0 + 1#64) (m := 7) (n := 8) (by decide)
                  have h8 : (ab 0 + 1#64) + 7#64 = ab 0 + 8#64 := by bv_omega
                  rw [s1, s2, h8]
                rw [hSplit16]
                refine wpOps_store_uninit (w := .w64) (addr := ab 0 + 8#64) (by sep_perm) rfl ?_
                wp_erased_pure
                refine wpOps_store_uninit (w := .w8) (addr := ab 0) (by sep_perm) rfl ?_
                refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _
                  (spec := ownerV4 customPtr kind (ab 0 + 8#64))
                  (F := ptsTo (ab 0) .full [3#8] ∗ ptsToUninit (ab 0 + 1#64) 7)
                  ⟨customPtr, kind, ab 0 + 8#64, hr, rfl, rfl, rfl⟩
                  (by
                    dsimp only [ownerV4, envGetList, envGet, List.map, List.getD, List.getElem?_cons_zero,
                      List.getElem?_cons_succ, Option.getD_some, Val.encodeLE, Val.as64]
                    rw [hsub]
                    change _ ⊢ (⌜ab 0 + 8#64 = ab 0 + 8#64 ∧ customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧
                      customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToU64 (ab 0 + 8#64) .full customPtr ∗
                      customRes customPtr kind) ∗ _
                    rw [ptsToU64]
                    exact Entails.trans (by sep_perm)
                      (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, hcNz, hcAl8, hcNw⟩ Entails.rfl))) ?_
                intro r0
                dsimp only [ownerV4]
                refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
                dsimp only [wpOps]
                refine wpTerm_br_erased (A := arm64V4Arch) ?_
                wp_erased_enter; dsimp only [wpOps]
                refine wpTerm_ret_erased (A := arm64V4Arch) ?_
                have hRec0 : ptsTo (ab 0) .full [3#8] ⊢ |==> ptsToUninit (ab 0) 1 := by
                  simpa using ptsTo_uninit_of_full (ab 0) [3#8]
                have hRec8 : ptsToU64 (ab 0 + 8#64) .full customPtr ⊢ |==> ptsToUninit (ab 0 + 8#64) 8 := by
                  simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (ab 0 + 8#64) (leBytes64 customPtr)
                refine Entails.trans (by sep_perm : _ ⊢
                  ptsTo (ab 0) .full [3#8] ∗ ptsToU64 (ab 0 + 8#64) .full customPtr ∗
                  (ptsToUninit (ab 0 + 1#64) 7 ∗ customPost)) ?_
                refine Entails.trans (sepConj_mono hRec0 (sepConj_mono hRec8 (bupd_intro _))) ?_
                refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _))
                  (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
                dsimp only [v4Spec, postP, stdDropGlueResultIoErrorSpec]; rw [hr]; dsimp only
                refine Entails.trans (by sep_perm : _ ⊢
                  (ptsToUninit (ab 0) 1 ∗ ptsToUninit (ab 0 + 1#64) 7 ∗ ptsToUninit (ab 0 + 8#64) 8) ∗ customPost) ?_
                exact sepConj_mono (pure_sepConj_intro_left hAbNw Entails.rfl) Entails.rfl
      exact hCase res rfl
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec cc1_0 (32 + ownerDropStack) v4Spec)
    (Nat.le_refl _)
    (fun rb => by dsimp [V4CallSpec.toAbiSpec, v4Spec, preP, stdDropGlueResultIoErrorSpec]; exact Entails.rfl)
    (fun _ _ => Entails.rfl) hOk

#derive_fn_specs sym "_RINvNtCs2kXltWtc1W_4core3ptr9drop_glueINtNtB4_6result6ResultuNtNtNtB4_2io5error5ErrorEECsiKaSbYLw9fL_3std"
  from std_drop_glue_result_io_error_atom_ok as std_drop_glue_result_io_error_sym_ok

end VerifiedLibraries.RustStd

end