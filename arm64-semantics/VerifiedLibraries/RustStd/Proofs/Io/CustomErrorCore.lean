/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra
public import VerifiedLibraries.RustStd.Proofs.Alloc.VecDropTemplates
public import VerifiedLibraries.RustStd.Proofs.Pure.RawVecPure

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Io.CustomErrorV4

/-!
# `core::io::error` & `alloc::io::error` Representations & Proofs (`CustomErrorCore`)

Representations and ProofLib V4 Shallow proofs (`@[fn_spec]` via `#derive_fn_specs`) for the
`libcore` and `liballoc` custom `io::Error` primitives:
1. **Representations**: `IoErrorRepr`, `CustomHeaderAt`, `CustomErrorPayload`, `DynErrorVtableAt`,
   `StringErrorAt`, `OsFunctionsAt`, `RustIoErrorAt`, and `RustResultUnitIoErrorAt`.
2. **`core::io::error`**: `Repr::new_custom`, `os_functions::get_os_functions`, `Custom::drop`,
   and `CustomOwner::drop`.
3. **`alloc::io::error`**: `drop_box_raw<Custom>`, `drop_box_raw<dyn Error+Send+Sync>`, and
   `custom_owner_from_box`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Tactics ProofLib.V4.Shallow
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Mallocng

/-! ## 1. Public Symbol Names & `core::io::error` Representations -/

abbrev ioOsFunctionsGlobalSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions12OS_FUNCTIONS"

abbrev ioReprNewCustomSym : String :=
  "_RNvMs0_NtNtNtCs2kXltWtc1W_4core2io5error4reprNtB5_4Repr10new_custom"

abbrev ioGetOsFunctionsSym : String :=
  "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functions"

abbrev ioCustomDropSym : String :=
  "_RNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4drop"

abbrev ioCustomOwnerDropSym : String :=
  "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"

abbrev ioCustomOwnerFromBoxSym : String :=
  "_RNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box"

abbrev ioErrorNewStrSym : String :=
  "_RINvMNtNtCshlmZ2E5RoO1_5alloc2io5errorNtNtNtCs2kXltWtc1W_4core2io5error5Error3newReECsiKaSbYLw9fL_3std"

/-- Pure bit-packed representation of `core::io::error::repr_bitpacked::Repr` (`usize` word). -/
inductive IoErrorRepr where
  /-- Tag `0`: static `SimpleMessage` pointer (`msgPtr ≠ 0`, `msgPtr &&& 3 = 0`, `kind` at `+0x10`). -/
  | simpleMessage (msgPtr : BitVec 64) (kind : BitVec 8)
  /-- Tag `1`: heap-allocated `Custom` pointer (`word = customPtr + 1`, `customPtr % 8 = 0`). -/
  | custom (customPtr : BitVec 64) (kind : BitVec 8)
  /-- Tag `2`: raw OS errno (`word = (code <<< 32) ||| 2`). -/
  | os (code : BitVec 32)
  /-- Tag `3`: inline `ErrorKind` discriminant (`word = (kind <<< 32) ||| 3`). -/
  | simple (kind : BitVec 8)
  deriving DecidableEq, Repr

/-- Bit-packed 64-bit `Repr` word corresponding to `repr`. -/
@[expose] def IoErrorRepr.word : IoErrorRepr → BitVec 64
  | .simpleMessage msgPtr _ => msgPtr
  | .custom customPtr _ => customPtr + 1#64
  | .os code => (code.zeroExtend 64 <<< 32) ||| 2#64
  | .simple kind => (kind.zeroExtend 64 <<< 32) ||| 3#64

/-- Whether `repr` is a heap-owning `Custom` variant (tag `1`). -/
@[expose] def IoErrorRepr.isCustom : IoErrorRepr → Bool
  | .custom _ _ => true
  | _ => false

/-- Pure `io::ErrorKind` discriminant (`u8`) returned by `io::Error::kind(&self)`. -/
@[expose] def IoErrorRepr.kindByte : IoErrorRepr → BitVec 8
  | .simpleMessage _ k => k
  | .custom _ k => k
  | .os code => Pure.decodeErrorKind code
  | .simple k => k

/-- Spatial ownership of the 40-byte `core::io::error::Custom` header at `customPtr`:
    `[+0x00] = dataPtr`, `[+0x08] = vtablePtr`, `[+0x10] = dropErrorFn`,
    `[+0x18] = dropCustomFn`, `[+0x20] = kind` (`u8`), `[+0x21..+0x28)` padding. -/
@[expose] def CustomHeaderAt (customPtr dataPtr vtablePtr dropErrorFn dropCustomFn : BitVec 64)
    (kind : BitVec 8) : SepProp :=
  ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
  ptsToU64 customPtr .full dataPtr ∗
  ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
  ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗
  ptsToU64 (customPtr + 24#64) .full dropCustomFn ∗
  ptsToU8 (customPtr + 32#64) .full kind ∗
  ptsToUninit (customPtr + 33#64) 7

/-- Higher-order `Custom` payload invariant at `customPtr`, exposing the `dropCustomFn` slot
    (`[+0x18]`) and `kind` byte (`[+0x20]`) alongside the remaining payload `body`. -/
@[expose] def CustomErrorPayload (customPtr : BitVec 64) (kind : BitVec 8)
    (dropCustomFn : BitVec 64) (body : SepProp) : SepProp :=
  ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (customPtr + 24#64) .full dropCustomFn ∗
  ptsToU8 (customPtr + 32#64) .full kind ∗
  body

/-- Read-only ownership of the 3-word header of a Rust `dyn Error + Send + Sync` vtable at
    `vtablePtr`: `[+0x00] = dropGlueFn`, `[+0x08] = size`, `[+0x10] = align`. -/
@[expose] def DynErrorVtableAt (vtablePtr dropGlueFn : BitVec 64) (size align : Nat)
    (dq : Dfrac := .discarded) : SepProp :=
  ⌜vtablePtr.toNat % 8 = 0 ∧ vtablePtr.toNat + 24 ≤ 2 ^ 64 ∧
    size < 2 ^ 64 ∧ align < 2 ^ 64⌝ ∗
  ptsToU64 vtablePtr dq dropGlueFn ∗
  ptsToU64 (vtablePtr + 8#64) dq (BitVec.ofNat 64 size) ∗
  ptsToU64 (vtablePtr + 16#64) dq (BitVec.ofNat 64 align)

/-- Owned 24-byte `Box<StringError>` payload at `boxPtr` (`StringError` is a transparent
    `String` triple `(cap, bufPtr, len)` backed by `Block boxPtr 24`). -/
@[expose] def StringErrorAt (Block : BitVec 64 → Nat → SepProp) (boxPtr : BitVec 64)
    (cap : Nat) (bufPtr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜boxPtr ≠ 0#64 ∧ boxPtr.toNat % 8 = 0 ∧ boxPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
  RustVecU8AtPtr Block boxPtr cap bufPtr bs maxReq ∗
  Block boxPtr 24

/-- Ownership of `core::io::error::os_functions::OS_FUNCTIONS` pointing to an `OsFunctions` table
    at `osFnsPtr` whose `+0x08` slot holds `decodeKindFn`. -/
@[expose] def OsFunctionsAt (pl : LinkPlacement) (osFnsPtr decodeKindFn : BitVec 64)
    (dqGlobal : Dfrac := .full) (dqTable : Dfrac := .discarded) : SepProp :=
  ⌜(pl.symAddr ioOsFunctionsGlobalSym).toNat % 8 = 0 ∧
    (pl.symAddr ioOsFunctionsGlobalSym).toNat + 8 ≤ 2 ^ 64 ∧
    osFnsPtr.toNat % 8 = 0 ∧ osFnsPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
  ptsToU64 (pl.symAddr ioOsFunctionsGlobalSym) dqGlobal osFnsPtr ∗
  ptsToU64 (osFnsPtr + 8#64) dqTable decodeKindFn

/-- Spatial ownership of a `std::io::Error` word at `errPtr` parameterized by `customRes` for
    tag-1 `Custom` payloads. -/
@[expose] def RustIoErrorAt (errPtr : BitVec 64) (repr : IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp := fun _ _ => emp) : SepProp :=
  ⌜errPtr.toNat % 8 = 0 ∧ errPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗
  ptsToU64 errPtr .full repr.word ∗
  match repr with
  | .simpleMessage msgPtr kind =>
      ⌜msgPtr ≠ 0#64 ∧ msgPtr &&& 3#64 = 0#64 ∧ msgPtr.toNat + 17 ≤ 2 ^ 64⌝ ∗
      ptsToU8 (msgPtr + 16#64) .discarded kind
  | .custom customPtr kind =>
      ⌜customPtr ≠ 0#64 ∧ customPtr.toNat % 8 = 0 ∧ customPtr.toNat + 40 ≤ 2 ^ 64⌝ ∗
      customRes customPtr kind
  | .os _ => emp
  | .simple _ => emp

/-- Spatial ownership of a niche-packed `Result<(), std::io::Error>` word at `resPtr`:
    `none` is `Ok(())` (`0#64`), and `some repr` is `Err(repr)` via `RustIoErrorAt`. -/
@[expose] def RustResultUnitIoErrorAt (resPtr : BitVec 64) (res : Option IoErrorRepr)
    (customRes : BitVec 64 → BitVec 8 → SepProp := fun _ _ => emp) : SepProp :=
  match res with
  | none =>
      ⌜resPtr.toNat % 8 = 0 ∧ resPtr.toNat + 8 ≤ 2 ^ 64⌝ ∗ ptsToU64 resPtr .full 0#64
  | some repr => RustIoErrorAt resPtr repr customRes

theorem CustomHeaderAt.toPayload {customPtr dataPtr vtablePtr dropErrorFn dropCustomFn : BitVec 64}
    {kind : BitVec 8} :
    CustomHeaderAt customPtr dataPtr vtablePtr dropErrorFn dropCustomFn kind ⊢
      CustomErrorPayload customPtr kind dropCustomFn
        (ptsToU64 customPtr .full dataPtr ∗
         ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
         ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗
         ptsToUninit (customPtr + 33#64) 7) := by
  unfold CustomHeaderAt CustomErrorPayload
  refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left h (by sep_perm)

theorem CustomHeaderAt.reclaim_uninit_bupd
    {customPtr dataPtr vtablePtr dropErrorFn dropCustomFn : BitVec 64} {kind : BitVec 8} :
    CustomHeaderAt customPtr dataPtr vtablePtr dropErrorFn dropCustomFn kind ⊢
      |==> ptsToUninit customPtr 40 := by
  unfold CustomHeaderAt
  refine pure_sepConj_elim_left fun _ => ?_
  have h0 : ptsToU64 customPtr .full dataPtr ⊢ |==> ptsToUninit customPtr 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full customPtr (leBytes64 dataPtr)
  have h1 : ptsToU64 (customPtr + 8#64) .full vtablePtr ⊢ |==> ptsToUninit (customPtr + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (customPtr + 8#64) (leBytes64 vtablePtr)
  have h2 : ptsToU64 (customPtr + 16#64) .full dropErrorFn ⊢ |==> ptsToUninit (customPtr + 16#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (customPtr + 16#64) (leBytes64 dropErrorFn)
  have h3 : ptsToU64 (customPtr + 24#64) .full dropCustomFn ⊢ |==> ptsToUninit (customPtr + 24#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (customPtr + 24#64) (leBytes64 dropCustomFn)
  have h4 : ptsToU8 (customPtr + 32#64) .full kind ⊢ |==> ptsToUninit (customPtr + 32#64) 1 := by
    simpa [ptsToU8] using ptsTo_uninit_of_full (customPtr + 32#64) [kind]
  have h5 : ptsToUninit (customPtr + 33#64) 7 ⊢ |==> ptsToUninit (customPtr + 33#64) 7 := bupd_intro _
  have hm :
      (ptsToUninit customPtr 8 ∗ ptsToUninit (customPtr + 8#64) 8 ∗
        ptsToUninit (customPtr + 16#64) 8 ∗ ptsToUninit (customPtr + 24#64) 8 ∗
        ptsToUninit (customPtr + 32#64) 1 ∗ ptsToUninit (customPtr + 33#64) 7) ⊢
      ptsToUninit customPtr 40 := by
    have s1 := ptsToUninit_add (addr := customPtr) (m := 8) (n := 32) (by decide)
    have s2 := ptsToUninit_add (addr := customPtr + 8#64) (m := 8) (n := 24) (by decide)
    have s3 := ptsToUninit_add (addr := customPtr + 16#64) (m := 8) (n := 16) (by decide)
    have s4 := ptsToUninit_add (addr := customPtr + 24#64) (m := 8) (n := 8) (by decide)
    have s5 := ptsToUninit_add (addr := customPtr + 32#64) (m := 1) (n := 7) (by decide)
    have a16 : (customPtr + 8#64) + 8#64 = customPtr + 16#64 := by bv_omega
    have a24 : (customPtr + 16#64) + 8#64 = customPtr + 24#64 := by bv_omega
    have a32 : (customPtr + 24#64) + 8#64 = customPtr + 32#64 := by bv_omega
    have a33 : (customPtr + 32#64) + 1#64 = customPtr + 33#64 := by bv_omega
    rw [a33] at s5; rw [a32, s5] at s4; rw [a24, s4] at s3; rw [a16, s3] at s2; rw [s2] at s1
    rw [s1]; sep_perm
  refine Entails.trans (sepConj_mono h0 (sepConj_mono h1 (sepConj_mono h2 (sepConj_mono h3 (sepConj_mono h4 h5))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact Entails.trans (bupd_sepConj _ _) (bupd_mono hm)

/-! ## Shared Private V4 Stepping Helpers -/

private theorem pure_elim_bot {Q : SepProp} : (⌜False⌝ : SepProp) ⊢ Q :=
  Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left False.elim)

private theorem v4_pre_args0 {P : SepProp} {Q : List Val → SepProp}
    (h : P ⊢ Q []) (args : List Val) :
    (match args with | [] => P | _ => ⌜False⌝) ⊢ Q args := by
  cases args with | nil => exact h | cons _ _ => exact pure_elim_bot

private theorem v4_pre_args1 {P : BitVec 64 → SepProp} {Q : List Val → SepProp}
    (h : ∀ x, P x ⊢ Q [.int .w64 x]) (args : List Val) :
    (match args with | [.int .w64 x] => P x | _ => ⌜False⌝) ⊢ Q args := by
  split
  · exact h _
  · exact pure_elim_bot

private theorem v4_pre_args2 {P : BitVec 64 → BitVec 64 → SepProp} {Q : List Val → SepProp}
    (h : ∀ x y, P x y ⊢ Q [.int .w64 x, .int .w64 y]) (args : List Val) :
    (match args with | [.int .w64 x, .int .w64 y] => P x y | _ => ⌜False⌝) ⊢ Q args := by
  split
  · exact h _ _
  · exact pure_elim_bot

private theorem v4_pre_args3 {P : BitVec 64 → BitVec 64 → BitVec 64 → SepProp}
    {R : SepProp} {Q : List Val → SepProp}
    (h : ∀ x y z, (P x y z ∗ R) ⊢ Q [.int .w64 x, .int .w64 y, .int .w64 z]) (args : List Val) :
    ((match args with | [.int .w64 x, .int .w64 y, .int .w64 z] => P x y z | _ => ⌜False⌝) ∗ R) ⊢
      Q args := by
  split
  · exact h _ _ _
  · exact Entails.trans (sepConj_elim_left _ _) pure_elim_bot

private theorem abiCallOk_of_pers_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx P : SepProp} [SepPersistent ctx] {spec : AbiSpec}
    (hP : ctx ⊢ P)
    (hok : AbiCallOk onExit entry ctx
      { stackNeed := spec.stackNeed
        pre := fun rb => P ∗ spec.pre rb
        post := spec.post }) :
    AbiCallOk onExit entry ctx spec := by
  refine AbiCallOk.of_exact_stack fun rb hsp => Reaches.dupl_pers ?_
  have hdup : (ctx ∗ ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ spec.pre rb) ⊢
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed ∗ (P ∗ spec.pre rb)) :=
    Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono hP (Entails.refl _))) (by sep_perm)
  exact Reaches.mono_pre hdup (hok rb spec.stackNeed hsp (Nat.le_refl _))

private theorem abiCallOk_bupd_pre {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {spec : AbiSpec} {P : MachineRegs → SepProp}
    (h : ∀ rb, P rb ⊢ |==> spec.pre rb)
    (hok : AbiCallOk onExit entry ctx spec) :
    AbiCallOk onExit entry ctx { stackNeed := spec.stackNeed, pre := P, post := spec.post } := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  exact Reaches.bupd_in_pre (Pre := ctx ∗ regsOwn rb ∗ StackBelow rb.sp spec.stackNeed)
    (by sep_perm) (h rb) (Reaches.mono_pre (by sep_perm) (hok rb spec.stackNeed hsp (Nat.le_refl _)))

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

private theorem wpOps_load_bs {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64} {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P F : SepProp} {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hPerm : P ⊢ ptsTo addr dq bs ∗ F)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (ptsTo addr dq bs ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k := by
  refine Entails.trans hPerm ?_
  refine Entails.trans (sepConj_mono_left F (shallow_ptsTo_noWrap (addr := addr) (dq := dq) (bs := bs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs) ∗ F ⊢
      ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNw => ?_
  let st := memStateSingleImmut dq addr bs
  rw [← memStateSingleImmut_interp_eq dq addr bs]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl hNw (memStateSingleImmut_wellSized dq addr bs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal w ⟨0, 0, w.bytes⟩ = Val.decodeLE w bs := by
    simp only [st, MemState.loadVal, MemState.readSlice, memStateSingleImmut, memStateOfEntries,
      List.getElem?_cons_zero, List.drop_zero, List.take_of_length_le (Nat.le_of_eq hLen)]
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

private theorem bytesLE_8_eq_leBytes64 (v : BitVec 64) :
    Arm64.Obj.bytesLE 8 v = leBytes64 v := by
  simp only [Arm64.Obj.bytesLE, leBytes64, AsmCore.leBytes64, List.range_succ, List.range_zero,
    List.map_cons, List.map_nil, List.nil_append, List.cons_append]

private theorem gotSlotFrozen_to_ptsToU64 (pl : LinkPlacement) (tgt : TargetRef) :
    GotSlotFrozen pl tgt ⊢ ptsToU64 (pl.gotSlot tgt) .discarded (pl.targetBase tgt) := by
  change ptsTo (pl.gotSlot tgt) .discarded (Arm64.Obj.bytesLE 8 (pl.targetBase tgt)) ⊢
    ptsTo (pl.gotSlot tgt) .discarded (leBytes64 (pl.targetBase tgt))
  rw [bytesLE_8_eq_leBytes64]; exact Entails.rfl

/-! ## 2. `core::io::error::repr::Repr::new_custom` (`8` B, `cc1_1`) -/

/-- Contract for `core::io::error::repr::Repr::new_custom(ptr)`: returns `ptr + 1#64` in `x0`. -/
@[expose] def reprNewCustomSpec (customPtr : BitVec 64) : AbiSpec where
  stackNeed := 0
  pre := fun rb => ⌜rb.x0 = customPtr⌝
  post := fun _ rb' => ⌜rb'.x0 = customPtr + 1#64⌝

#derive_abi_frames reprNewCustomSpec

theorem repr_new_custom_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvMs0_NtNtNtCs2kXltWtc1W_4core2io5error4reprNtB5_4Repr10new_customAtom pl)
    (customPtr : BitVec 64) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs0_NtNtNtCs2kXltWtc1W_4core2io5error4reprNtB5_4Repr10new_customAtom.id)
      ctx (reprNewCustomSpec customPtr) := by
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64, calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 1
      pre := fun args => match args with | [.int .w64 x] => ⌜x = customPtr⌝ | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = [.int .w64 (customPtr + 1#64)]⌝ }
  have hLower := IoV4.reprNewCustom_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx) hCode
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.reprNewCustomAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1_1 0 v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.reprNewCustom_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args1 (fun x => ?_) args
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun hx => ?_)
      subst hx
      dsimp only [IoV4.reprNewCustom_l2, wpFnTerm]
      wp_erased_enter
      wp_erased_pure
      dsimp only [wpOps]
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_intro rfl)) (bupd_intro _))
  refine AbiCallOk.conseq (Nat.le_refl 0)
    (fun rb => by change ⌜rb.x0 = customPtr⌝ ⊢ ⌜rb.x0 = customPtr⌝; exact Entails.rfl)
    (fun _ rb' => by
      change ⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 (customPtr + 1#64)]⌝ ⊢
        ⌜rb'.x0 = customPtr + 1#64⌝
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) (pure_sepConj_elim_left fun h => ?_)
      exact pure_intro (by simpa using h)) hOk

#derive_fn_specs sym "_RNvMs0_NtNtNtCs2kXltWtc1W_4core2io5error4reprNtB5_4Repr10new_custom"
  from repr_new_custom_atom_ok as repr_new_custom_sym_ok

/-! ## 3. `core::io::error::os_functions::get_os_functions` (`16` B, `cc0_1`) -/

/-- Contract for `core::io::error::os_functions::get_os_functions()`: loads the 8-byte
    `OsFunctions` pointer from `OS_FUNCTIONS` and returns it in `x0`. -/
@[expose] def getOsFunctionsSpec (pl : LinkPlacement) (osFnsPtr : BitVec 64)
    (dq : Dfrac := .full) : AbiSpec where
  stackNeed := 0
  pre := fun _ => ptsToU64 (pl.symAddr ioOsFunctionsGlobalSym) dq osFnsPtr
  post := fun _ rb' =>
    ⌜rb'.x0 = osFnsPtr⌝ ∗ ptsToU64 (pl.symAddr ioOsFunctionsGlobalSym) dq osFnsPtr

#derive_abi_frames getOsFunctionsSpec

theorem get_os_functions_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functionsAtom pl)
    (hGot : ctx ⊢ GotSlotFrozen pl (.sym ioOsFunctionsGlobalSym false))
    (osFnsPtr : BitVec 64) (dq : Dfrac := .full) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functionsAtom.id)
      ctx (getOsFunctionsSpec pl osFnsPtr dq) := by
  let gotAddr := pl.gotSlot (.sym ioOsFunctionsGlobalSym false)
  let globAddr := pl.symAddr ioOsFunctionsGlobalSym
  let gotPts := ptsToU64 gotAddr .discarded globAddr
  have hGotPts : ctx ⊢ gotPts :=
    Entails.trans hGot (by simpa [gotPts, gotAddr, globAddr, LinkPlacement.targetBase] using
      gotSlotFrozen_to_ptsToU64 pl (.sym ioOsFunctionsGlobalSym false))
  refine abiCallOk_of_pers_pre hGotPts ?_
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym => if sym == 0 then gotAddr else 0#64
      calls := fun _ _ _ => False, callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 1
      pre := fun args => match args with
        | [] => gotPts ∗ ptsToU64 globAddr dq osFnsPtr
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = [.int .w64 osFnsPtr]⌝ ∗ ptsToU64 globAddr dq osFnsPtr }
  have hLower := IoV4.getOsFunctions_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    hCode ⟨rfl, hGot⟩
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.getOsFunctionsAtom.id) ctx
      (V4CallSpec.toAbiSpec cc0_1 0 v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.getOsFunctions_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args0 ?_ args
      dsimp only [IoV4.getOsFunctions_l2, wpFnTerm]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_load_ptsToU64 (addr := gotAddr) (v := globAddr) (dq := .discarded)
        Entails.rfl (by dsimp [envGet, envCtx, arm64V4Arch]) ?_
      refine wpOps_load_ptsToU64 (addr := globAddr) (v := osFnsPtr) (dq := dq)
        (by sep_perm) rfl ?_
      dsimp only [wpOps]
      refine wpTerm_ret_erased (A := arm64V4Arch) ?_
      refine Entails.trans (sepConj_elim_left _ gotPts) ?_
      exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
        (Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl)) (bupd_intro _))
  exact AbiCallOk.conseq (spec := V4CallSpec.toAbiSpec cc0_1 0 v4Spec) (Nat.le_refl 0)
    (fun _ => Entails.rfl)
    (fun _ rb' => by
      change (⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 osFnsPtr]⌝ ∗ _) ⊢ _
      refine pure_sepConj_elim_left fun h => pure_sepConj_intro_left (by simpa using h) Entails.rfl)
    hOk

#derive_fn_specs sym "_RNvNtNtNtCs2kXltWtc1W_4core2io5error12os_functions16get_os_functions"
  from get_os_functions_atom_ok as get_os_functions_sym_ok

/-! ## 4. `core::io::error::Custom::drop` (`16` B, `cc1_0`, indirect tail `br`) -/

/-- Higher-order contract for `core::io::error::Custom::drop(&mut self)`:
    loads `(dataPtr, vtablePtr, dropErrorFn)` from `[customPtr .. customPtr + 24)` and tail-calls
    `dropErrorFn(dataPtr, vtablePtr)`. -/
@[expose] def customDropSpec (customPtr dataPtr vtablePtr dropErrorFn : BitVec 64)
    (Pre Post : SepProp) (dropErrorStack : Nat) : AbiSpec where
  stackNeed := dropErrorStack
  pre := fun rb =>
    ⌜rb.x0 = customPtr⌝ ∗
    ptsToU64 customPtr .full dataPtr ∗
    ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
    ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗
    Pre
  post := fun _ _ =>
    ptsToU64 customPtr .full dataPtr ∗
    ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
    ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗
    Post

#derive_abi_frames customDropSpec

theorem custom_drop_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4dropAtom pl)
    (customPtr dataPtr vtablePtr dropErrorFn : BitVec 64)
    (Pre Post : SepProp) (dropErrorStack : Nat)
    (hDropError : AbiCallOk onExit dropErrorFn ctx
      { stackNeed := dropErrorStack
        pre := fun rb => ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr⌝ ∗ Pre
        post := fun _ _ => Post }) :
    AbiCallOk onExit
      (pl.atomAddr rNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4dropAtom.id)
      ctx (customDropSpec customPtr dataPtr vtablePtr dropErrorFn Pre Post dropErrorStack) := by
  let dropErrV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 0
      pre := fun args => match args with
        | [.int .w64 x, .int .w64 y] => ⌜x = dataPtr ∧ y = vtablePtr⌝ ∗ Pre
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ Post }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec => fnPtr = dropErrorFn ∧ cc = ccId_gpr 2 0 ∧ spec = dropErrV4 }
  have hDropErrFn : ctx ⊢ FnSpecAt onExit dropErrorFn
      (V4CallSpec.toCallSpec (CallSig.c 2 0 dropErrorStack .sysv) dropErrV4) :=
    fnSpecAt_v4_of_abiCallOk_c (nArgs := 2) (nRets := 0) (Nat.le_refl _)
      (fun _ => Entails.rfl)
      (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl)
      hDropError
  have hLower := IoV4.customDrop_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    dropErrorStack hCode (fun fnPtr spec ⟨hfn, _, hsp⟩ => by subst hfn; subst hsp; exact hDropErrFn)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x] =>
            ⌜x = customPtr⌝ ∗
            ptsToU64 customPtr .full dataPtr ∗
            ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
            ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗
            Pre
        | _ => ⌜False⌝
      post := fun _ _ =>
        ptsToU64 customPtr .full dataPtr ∗
        ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
        ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗
        Post }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.customDropAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1_0 dropErrorStack v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.customDrop_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args1 (fun x => ?_) args
      refine pure_sepConj_elim_left fun hx => ?_; subst hx
      dsimp only [IoV4.customDrop_l2, wpFnTerm]
      wp_erased_enter
      refine wpOps_load_ptsToU64 (addr := x) (v := dataPtr) (dq := .full) Entails.rfl rfl ?_
      wp_erased_pure
      refine wpOps_load_ptsToU64 (addr := x + 8#64) (v := vtablePtr) (dq := .full)
        (by sep_perm) rfl ?_
      wp_erased_pure
      refine wpOps_load_ptsToU64 (addr := x + 16#64) (v := dropErrorFn) (dq := .full)
        (by sep_perm) rfl ?_
      dsimp only [wpOps]
      refine wpTerm_tailCallInd_erased (A := arm64V4Arch) (tgt := dropErrorFn) (spec := dropErrV4)
        (F := ptsToU64 x .full dataPtr ∗ ptsToU64 (x + 8#64) .full vtablePtr ∗
          ptsToU64 (x + 16#64) .full dropErrorFn) rfl ⟨rfl, rfl, rfl⟩ ?_ ?_
      · dsimp only [dropErrV4, envGetList, envGet]
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ Entails.rfl))
      · intro rets
        dsimp only [dropErrV4, v4Spec]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
          (Entails.trans (sepConj_mono_right _ (by sep_perm)) (bupd_intro _))
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

#derive_fn_specs sym "_RNvXs9_NtNtCs2kXltWtc1W_4core2io5errorNtB5_6CustomNtNtNtB9_3ops4drop4Drop4drop"
  from custom_drop_atom_ok as custom_drop_sym_ok

/-! ## 5. `core::io::error::CustomOwner::drop` (`12` B, `cc1_0`, indirect tail `br`) -/

/-- Higher-order contract for `core::io::error::CustomOwner::drop(&mut self)`:
    loads `customPtr = [ownerPtr]`, loads `dropCustomFn = [customPtr + 0x18]`, and tail-calls
    `dropCustomFn(customPtr)` handing it ownership of `[customPtr + 0x18]` and `Pre`. -/
@[expose] def customOwnerDropSpec (ownerPtr customPtr dropCustomFn : BitVec 64)
    (Pre Post : SepProp) (dropCustomStack : Nat) : AbiSpec where
  stackNeed := dropCustomStack
  pre := fun rb =>
    ⌜rb.x0 = ownerPtr⌝ ∗
    ptsToU64 ownerPtr .full customPtr ∗
    ptsToU64 (customPtr + 24#64) .full dropCustomFn ∗
    Pre
  post := fun _ _ =>
    ptsToU64 ownerPtr .full customPtr ∗ Post

#derive_abi_frames customOwnerDropSpec

theorem custom_owner_drop_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hCode : ctx ⊢ CodeAtomLoaded
      rNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4dropAtom pl)
    (ownerPtr customPtr dropCustomFn : BitVec 64)
    (Pre Post : SepProp) (dropCustomStack : Nat)
    (hDropCustom : AbiCallOk onExit dropCustomFn ctx
      { stackNeed := dropCustomStack
        pre := fun rb =>
          ⌜rb.x0 = customPtr⌝ ∗ ptsToU64 (customPtr + 24#64) .full dropCustomFn ∗ Pre
        post := fun _ _ => Post }) :
    AbiCallOk onExit
      (pl.atomAddr rNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4dropAtom.id)
      ctx (customOwnerDropSpec ownerPtr customPtr dropCustomFn Pre Post dropCustomStack) := by
  let dropCustV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x] => ⌜x = customPtr⌝ ∗ ptsToU64 (customPtr + 24#64) .full dropCustomFn ∗ Pre
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ Post }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun fnPtr cc spec => fnPtr = dropCustomFn ∧ cc = ccId_gpr 1 0 ∧ spec = dropCustV4 }
  have hDropCustFn : ctx ⊢ FnSpecAt onExit dropCustomFn
      (V4CallSpec.toCallSpec (CallSig.c 1 0 dropCustomStack .sysv) dropCustV4) :=
    fnSpecAt_v4_of_abiCallOk_c (nArgs := 1) (nRets := 0) (Nat.le_refl _)
      (fun _ => Entails.rfl)
      (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl)
      hDropCustom
  have hLower := IoV4.customOwnerDrop_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    dropCustomStack hCode (fun fnPtr spec ⟨hfn, _, hsp⟩ => by subst hfn; subst hsp; exact hDropCustFn)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x] =>
            ⌜x = ownerPtr⌝ ∗ ptsToU64 ownerPtr .full customPtr ∗
            ptsToU64 (customPtr + 24#64) .full dropCustomFn ∗ Pre
        | _ => ⌜False⌝
      post := fun _ _ => ptsToU64 ownerPtr .full customPtr ∗ Post }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.customOwnerDropAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1_0 dropCustomStack v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.customOwnerDrop_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args1 (fun x => ?_) args
      refine pure_sepConj_elim_left fun hx => ?_; subst hx
      dsimp only [IoV4.customOwnerDrop_l2, wpFnTerm]
      wp_erased_enter
      refine wpOps_load_ptsToU64 (addr := x) (v := customPtr) (dq := .full) Entails.rfl rfl ?_
      wp_erased_pure
      refine wpOps_load_ptsToU64 (addr := customPtr + 24#64) (v := dropCustomFn) (dq := .full)
        (by sep_perm) rfl ?_
      dsimp only [wpOps]
      refine wpTerm_tailCallInd_erased (A := arm64V4Arch) (tgt := dropCustomFn) (spec := dropCustV4)
        (F := ptsToU64 x .full customPtr) rfl ⟨rfl, rfl, rfl⟩ ?_ ?_
      · dsimp only [dropCustV4, envGetList, envGet]
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      · intro rets
        dsimp only [dropCustV4, v4Spec]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
        exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
          (Entails.trans (sepConj_mono_right _ (by sep_perm)) (bupd_intro _))
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

#derive_fn_specs sym "_RNvXsd_NtNtCs2kXltWtc1W_4core2io5errorNtB5_11CustomOwnerNtNtNtB9_3ops4drop4Drop4drop"
  from custom_owner_drop_atom_ok as custom_owner_drop_sym_ok

/-! ## 6. `alloc::io::error::custom_owner_from_box::drop_box_raw<Custom>` (`72` B, `cc1_0`) -/

/-- Pool-polymorphic contract for `drop_box_raw<Custom>(customPtr)`:
    calls `Custom::drop(customPtr)` (transforming `Pre` into `Post ∗ Heap bMid`) and then frees
    the 40-byte `Custom` box via `__rust_dealloc(customPtr, 40, 8)`. -/
@[expose] def dropBoxRawCustomSpec {B : Type} (Heap : B → SepProp)
    (Block : BitVec 64 → Nat → SepProp) (afterDealloc : B → Nat → B) (bMid : B)
    (customPtr dataPtr vtablePtr dropErrorFn dropCustomFn : BitVec 64) (kind : BitVec 8)
    (Pre Post : SepProp) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = customPtr⌝ ∗
    CustomHeaderAt customPtr dataPtr vtablePtr dropErrorFn dropCustomFn kind ∗
    Block customPtr 40 ∗
    Pre
  post := fun _ _ => Post ∗ Heap (afterDealloc bMid 40)

#derive_abi_frames dropBoxRawCustomSpec

@[fn_spec "_RINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8"]
theorem drop_box_raw_custom_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (afterDealloc : B → Nat → B) (bMid : B)
    (customPtr dataPtr vtablePtr dropErrorFn dropCustomFn : BitVec 64) (kind : BitVec 8)
    (Pre Post : SepProp) (customDropStack deallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom pl)
    (hVenDrop : pl.veneerAt
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id 0x10 = none)
    (hVenDealloc : pl.veneerAt
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id 0x28 = none)
    (hNotUndefDrop : pl.isUndefWeakTarget (.sym ioCustomDropSym false) = false)
    (hNotUndefDealloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) = false)
    (hCustomDrop : AbiCallOk onExit (pl.symAddr ioCustomDropSym) ctx
      (customDropSpec customPtr dataPtr vtablePtr dropErrorFn Pre (Post ∗ Heap bMid) customDropStack))
    (hDealloc : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (rustDeallocPoolSpec Heap Block deallocStack afterDealloc bMid customPtr 40 8)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id)
      ctx (dropBoxRawCustomSpec Heap Block afterDealloc bMid customPtr dataPtr vtablePtr
        dropErrorFn dropCustomFn kind Pre Post (32 + Nat.max customDropStack deallocStack)) := by
  let dropV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x] =>
            ⌜x = customPtr⌝ ∗ ptsToU64 customPtr .full dataPtr ∗
            ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
            ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗ Pre
        | _ => ⌜False⌝
      post := fun _ rets =>
        ⌜rets = []⌝ ∗ ptsToU64 customPtr .full dataPtr ∗
        ptsToU64 (customPtr + 8#64) .full vtablePtr ∗
        ptsToU64 (customPtr + 16#64) .full dropErrorFn ∗ Post ∗ Heap bMid }
  let deallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 0
      pre := fun args => match args with
        | [.int .w64 p, .int .w64 sz, .int .w64 al] =>
            ⌜p = customPtr ∧ sz = 40#64 ∧ al = 8#64⌝ ∗
            CustomHeaderAt customPtr dataPtr vtablePtr dropErrorFn dropCustomFn kind ∗
            Block customPtr 40 ∗ Heap bMid
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ Heap (afterDealloc bMid 40) }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec =>
        (sym = 0 ∧ cc = ccId_gpr 1 0 ∧ spec = dropV4) ∨
        (sym = 1 ∧ cc = ccId_gpr 3 0 ∧ spec = deallocV4)
      callsInd := fun _ _ _ => False }
  have hDropFn : ctx ⊢ FnSpecAt onExit (pl.symAddr ioCustomDropSym)
      (V4CallSpec.toCallSpec (CallSig.c 1 0 customDropStack .sysv) dropV4) :=
    fnSpecAt_v4_of_abiCallOk_c (nArgs := 1) (nRets := 0) (Nat.le_refl _)
      (fun _ => Entails.rfl)
      (fun _ _ => by dsimp only [customDropSpec]; exact pure_sepConj_intro_left rfl (by sep_perm))
      hCustomDrop
  have hDeallocHdr : AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      { stackNeed := deallocStack
        pre := fun rb =>
          ⌜rb.x0 = customPtr ∧ rb.x1 = 40#64 ∧ rb.x2 = 8#64⌝ ∗
          CustomHeaderAt customPtr dataPtr vtablePtr dropErrorFn dropCustomFn kind ∗
          Block customPtr 40 ∗ Heap bMid
        post := fun _ _ => Heap (afterDealloc bMid 40) } :=
    abiCallOk_bupd_pre (fun rb => by
      dsimp only [rustDeallocPoolSpec]
      refine pure_sepConj_elim_left fun ⟨hp, hsz, hal⟩ => ?_
      refine Entails.trans (sepConj_mono_left _ CustomHeaderAt.reclaim_uninit_bupd) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      exact pure_sepConj_intro_left ⟨hp, hsz, hal, by decide, Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide⟩
        Entails.rfl) hDealloc
  have hDeallocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
      (V4CallSpec.toCallSpec (CallSig.c 3 0 deallocStack .sysv) deallocV4) :=
    fnSpecAt_v4_of_abiCallOk_c (nArgs := 3) (nRets := 0) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl) hDeallocHdr
  have hLower := IoV4.dropBoxRawCustom_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    customDropStack deallocStack hCode hVenDrop hVenDealloc
    (fun spec h => by rcases h with ⟨_, _, rfl⟩ | ⟨h0, _⟩; exact ⟨hNotUndefDrop, hDropFn⟩; cases h0)
    (fun spec h => by rcases h with ⟨h0, _⟩ | ⟨_, _, rfl⟩; cases h0; exact ⟨hNotUndefDealloc, hDeallocFn⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with
        | [.int .w64 x] =>
            ⌜x = customPtr⌝ ∗
            CustomHeaderAt customPtr dataPtr vtablePtr dropErrorFn dropCustomFn kind ∗
            Block customPtr 40 ∗ Pre
        | _ => ⌜False⌝
      post := fun _ _ => Post ∗ Heap (afterDealloc bMid 40) }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.dropBoxRawCustomAtom.id) ctx
      (V4CallSpec.toAbiSpec cc1_0 (32 + Nat.max customDropStack deallocStack) v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.dropBoxRawCustom_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args1 (fun x => ?_) args
      refine pure_sepConj_elim_left fun hx => ?_; subst hx
      unfold CustomHeaderAt
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hCust => ?_)
      dsimp only [IoV4.dropBoxRawCustom_l2, wpFnTerm]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := dropV4)
        (F := ptsToU64 (x + 24#64) .full dropCustomFn ∗ ptsToU8 (x + 32#64) .full kind ∗
          ptsToUninit (x + 33#64) 7 ∗ Block x 40)
        (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
      · dsimp only [dropV4, envGetList, envGet]
        refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left rfl Entails.rfl))
      · intro rets
        dsimp only [dropV4]
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hrets => ?_)
        subst hrets
        wp_erased_pure
        dsimp only [wpOps]
        refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := deallocV4) (F := Post)
          (Or.inr ⟨rfl, rfl, rfl⟩) ?_ ?_
        · dsimp only [deallocV4, CustomHeaderAt, envGetList, envGet]
          refine Entails.trans (by sep_perm) (sepConj_mono_left _
            (pure_sepConj_intro_left ⟨by simp [evalBinOp, argAt, Val.asInt], rfl, rfl⟩
              (sepConj_mono_left _ (pure_sepConj_intro_left hCust Entails.rfl))))
        · intro rets'
          dsimp only [deallocV4, v4Spec]
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
          exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
            (Entails.trans (sepConj_mono_right _ (by sep_perm)) (bupd_intro _))
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

/-! ## 7. `alloc::io::error::custom_owner_from_box::drop_box_raw<dyn Error+Send+Sync>` (`120` B, `cc2_0`) -/

/-- Pool-polymorphic contract for `drop_box_raw<dyn Error+Send+Sync>(dataPtr, vtablePtr)`:
    if `[vtablePtr] ≠ 0`, runs the vtable `drop_in_place` hook on `dataPtr`; then, if
    `[vtablePtr + 8] = size > 0`, frees `dataPtr` via `__rust_dealloc(dataPtr, size, align)`. -/
@[expose] def dropBoxRawDynErrorSpec {B : Type} (Heap : B → SepProp)
    (afterDealloc : B → Nat → B) (bMid : B)
    (dataPtr vtablePtr dropGlueFn : BitVec 64) (size align : Nat) (dqVt : Dfrac)
    (ObjPre Post : SepProp) (stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vtablePtr ∧
      (0 < size → Pure.IsPow2Align16 align ∧ align ≤ size)⌝ ∗
    DynErrorVtableAt vtablePtr dropGlueFn size align dqVt ∗
    ObjPre
  post := fun _ _ =>
    DynErrorVtableAt vtablePtr dropGlueFn size align dqVt ∗
    Post ∗
    (if size = 0 then emp else Heap (afterDealloc bMid size))

#derive_abi_frames dropBoxRawDynErrorSpec

@[fn_spec "_RINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8"]
theorem drop_box_raw_dyn_error_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (afterDealloc : B → Nat → B) (bMid : B)
    (dataPtr vtablePtr dropGlueFn : BitVec 64) (size align : Nat) (dqVt : Dfrac)
    (ObjPre ObjMid Post : SepProp) (dropGlueStack deallocStack : Nat)
    (hCode : ctx ⊢ CodeAtomLoaded
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom pl)
    (hVenDealloc : pl.veneerAt
      rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom.id 0x44 = none)
    (hNotUndefDealloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false) = false)
    (hDropNull : dropGlueFn = 0#64 → ObjPre ⊢ ObjMid)
    (hDropNonNull : dropGlueFn ≠ 0#64 →
      AbiCallOk onExit dropGlueFn ctx
        { stackNeed := dropGlueStack
          pre := fun rb => ⌜rb.x0 = dataPtr⌝ ∗ ObjPre
          post := fun _ _ => ObjMid })
    (hMidZst : size = 0 → ObjMid ⊢ Post)
    (hMidAlloc : 0 < size → ObjMid ⊢ ptsToUninit dataPtr size ∗ Block dataPtr size ∗ Heap bMid ∗ Post)
    (hDealloc : 0 < size → Pure.IsPow2Align16 align → align ≤ size →
      AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
        (rustDeallocPoolSpec Heap Block deallocStack afterDealloc bMid dataPtr size align)) :
    AbiCallOk onExit
      (pl.atomAddr rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom.id)
      ctx (dropBoxRawDynErrorSpec Heap afterDealloc bMid dataPtr vtablePtr dropGlueFn
        size align dqVt ObjPre Post (48 + Nat.max dropGlueStack deallocStack)) := by
  let dropV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 0
      pre := fun args => match args with | [.int .w64 x] => ⌜x = dataPtr⌝ ∗ ObjPre | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ ObjMid }
  let deallocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 0
      pre := fun args => match args with
        | [.int .w64 p, .int .w64 sz, .int .w64 al] =>
            ⌜p = dataPtr ∧ sz = BitVec.ofNat 64 size ∧ al = BitVec.ofNat 64 align ∧
              0 < size ∧ Pure.IsPow2Align16 align ∧ align ≤ size⌝ ∗
            ptsToUninit dataPtr size ∗ Block dataPtr size ∗ Heap bMid
        | _ => ⌜False⌝
      post := fun _ rets => ⌜rets = []⌝ ∗ Heap (afterDealloc bMid size) }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 3 0 ∧ spec = deallocV4 ∧
        0 < size ∧ Pure.IsPow2Align16 align ∧ align ≤ size
      callsInd := fun fnPtr cc spec => fnPtr = dropGlueFn ∧ dropGlueFn ≠ 0#64 ∧
        cc = ccId_gpr 1 0 ∧ spec = dropV4 }
  have hLower := IoV4.dropBoxRawDynError_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    dropGlueStack deallocStack hCode hVenDealloc
    (fun fnPtr spec ⟨hfn, hne, _, hsp⟩ => by
      subst hfn; subst hsp
      exact fnSpecAt_v4_of_abiCallOk_c (nArgs := 1) (nRets := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl) (hDropNonNull hne))
    (fun spec ⟨_, _, hsp, hpos, hal, hle⟩ => by
      subst hsp
      refine ⟨hNotUndefDealloc, fnSpecAt_v4_of_abiCallOk_c (nArgs := 3) (nRets := 0) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => pure_sepConj_intro_left rfl Entails.rfl) (hDealloc hpos hal hle)⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 0
      pre := fun args => match args with
        | [.int .w64 x, .int .w64 y] =>
            ⌜x = dataPtr ∧ y = vtablePtr ∧ (0 < size → Pure.IsPow2Align16 align ∧ align ≤ size)⌝ ∗
            DynErrorVtableAt vtablePtr dropGlueFn size align dqVt ∗ ObjPre
        | _ => ⌜False⌝
      post := fun _ _ =>
        DynErrorVtableAt vtablePtr dropGlueFn size align dqVt ∗
        Post ∗ (if size = 0 then emp else Heap (afterDealloc bMid size)) }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.dropBoxRawDynErrorAtom.id) ctx
      (V4CallSpec.toAbiSpec cc2_0 (48 + Nat.max dropGlueStack deallocStack) v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      have hAE : allocaRes IoV4.dropBoxRawDynError_l2.allocas ab = emp := rfl
      rw [hAE, sepConj_emp]
      refine v4_pre_args2 (fun x y => ?_) args
      refine pure_sepConj_elim_left fun ⟨hx, hy, hAl⟩ => ?_; subst hx; subst hy
      unfold DynErrorVtableAt
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hVt => ?_)
      have hBlk2 :
          (ptsToU64 y dqVt dropGlueFn ∗ ptsToU64 (y + 8#64) dqVt (BitVec.ofNat 64 size) ∗
           ptsToU64 (y + 16#64) dqVt (BitVec.ofNat 64 align) ∗ ObjMid) ⊢
          wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } IoV4.dropBoxRawDynError_l2 ab
            (fun _ => |==> (emp ∗ (DynErrorVtableAt y dropGlueFn size align dqVt ∗ Post ∗
              if size = 0 then emp else Heap (afterDealloc bMid size))))
            (fun _ => |==> (emp ∗ (DynErrorVtableAt y dropGlueFn size align dqVt ∗ Post ∗
              if size = 0 then emp else Heap (afterDealloc bMid size))))
            (fun out _ => onExit out) 2 [.int .w64 x, .int .w64 y] := by
        dsimp only [IoV4.dropBoxRawDynError_l2]
        wp_erased_enter
        wp_erased_pure
        refine wpOps_load_ptsToU64 (addr := y + 8#64) (v := BitVec.ofNat 64 size) (dq := dqVt)
          (by sep_perm) rfl ?_
        wp_erased_pure
        dsimp only [wpOps]
        by_cases hsz : size = 0
        · subst hsz
          refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by rfl) ?_
          wp_erased_enter
          dsimp only [wpOps]
          refine wpTerm_ret_erased (A := arm64V4Arch) ?_
          simp only [↓reduceIte, sepConj_emp]
          refine Entails.trans (by sep_perm) (Entails.trans (Entails.of_eq (emp_sepConj _).symm)
            (Entails.trans (sepConj_mono_right _ ?_) (bupd_intro _)))
          unfold DynErrorVtableAt
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hMidZst rfl)))) ?_
          exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left hVt Entails.rfl))
        · have hpos : 0 < size := Nat.pos_of_ne_zero hsz
          have hsz_ne : BitVec.ofNat 64 size ≠ 0#64 := by
            intro h0
            have := congrArg BitVec.toNat h0
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hVt.2.2.1] at this; omega
          have hcmp : (BitVec.ofNat 64 size == 0#64) = false := beq_false_of_ne hsz_ne
          refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool, hcmp]) ?_
          wp_erased_enter
          wp_erased_pure
          refine wpOps_load_ptsToU64 (addr := y + 16#64) (v := BitVec.ofNat 64 align) (dq := dqVt)
            (by sep_perm) rfl ?_
          wp_erased_pure
          dsimp only [wpOps]
          obtain ⟨hPow, hLe⟩ := hAl hpos
          refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hMidAlloc hpos)))) ?_
          refine wpTerm_tailCall_erased (A := arm64V4Arch) (spec := deallocV4)
            (F := DynErrorVtableAt y dropGlueFn size align dqVt ∗ Post)
            ⟨rfl, rfl, rfl, hpos, hPow, hLe⟩ ?_ ?_
          · dsimp only [deallocV4, DynErrorVtableAt, envGetList, envGet]
            refine Entails.trans (by sep_perm) (sepConj_mono
              (pure_sepConj_intro_left ⟨by simp, rfl, rfl, hpos, hPow, hLe⟩ Entails.rfl)
              (sepConj_mono_left _ (pure_sepConj_intro_left hVt Entails.rfl)))
          · intro rets'
            dsimp only [deallocV4]
            simp only [hsz, ↓reduceIte]
            refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun _ => ?_)
            exact Entails.trans (Entails.of_eq (emp_sepConj _).symm)
              (Entails.trans (sepConj_mono_right _ (by sep_perm)) (bupd_intro _))
      dsimp only [IoV4.dropBoxRawDynError_l2, wpFnTerm]
      wp_erased_enter
      refine wpOps_load_ptsToU64 (addr := y) (v := dropGlueFn) (dq := dqVt) (by sep_perm) rfl ?_
      wp_erased_pure
      dsimp only [wpOps]
      by_cases hfn : dropGlueFn = 0#64
      · subst hfn
        refine wpTerm_condBr_true_erased (A := arm64V4Arch) (by rfl) ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hDropNull rfl)))) ?_
        dsimp only [v4Spec, envGetList, envGet]
        simp only [BitVec.zero_or]
        exact hBlk2
      · have hcmp : (dropGlueFn == 0#64) = false := beq_false_of_ne hfn
        refine wpTerm_condBr_false_erased (A := arm64V4Arch) (by simp [envGet, Val.asBool, hcmp]) ?_
        wp_erased_enter
        wp_erased_pure
        refine wpOps_callInd_erased_rule arm64V4Arch envCtx _ ab _ (spec := dropV4)
          (F := ptsToU64 y dqVt dropGlueFn ∗ ptsToU64 (y + 8#64) dqVt (BitVec.ofNat 64 size) ∗
            ptsToU64 (y + 16#64) dqVt (BitVec.ofNat 64 align))
          ⟨rfl, hfn, rfl, rfl⟩ ?_ ?_
        · dsimp only [dropV4, envGetList, envGet]
          refine Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left (by simp) Entails.rfl))
        · intro rets
          dsimp only [dropV4, v4Spec]
          refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun hrets => ?_)
          subst hrets
          dsimp only [wpOps]
          refine wpTerm_br_erased (A := arm64V4Arch) ?_
          dsimp only [envGetList, envGet]
          simp only [BitVec.zero_or]
          exact Entails.trans (by sep_perm) hBlk2
  exact AbiCallOk.conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hOk

/-! ## 8. `alloc::io::error::custom_owner_from_box` (`140` B, `cc3_1`, `80` B frame) -/

/-- Pool-polymorphic contract for `alloc::io::error::custom_owner_from_box(kind, dataPtr, vtablePtr)`:
    allocates a 40-byte `Custom` header (`align = 8`), populates `(dataPtr, vtablePtr,
    drop_box_raw<dyn Error>, drop_box_raw<Custom>, kind)`, and returns `customPtr` in `x0`. -/
@[expose] def customOwnerFromBoxSpec {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : AllocOnlyPoolOps B onExit pl) (b : B) (kind : BitVec 8)
    (dataPtr vtablePtr : BitVec 64) : AbiSpec where
  stackNeed := 80 + ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0.truncate 8 = kind ∧ rb.x1 = dataPtr ∧ rb.x2 = vtablePtr ∧ ops.CanAlloc b 40 8⌝ ∗
    ops.Heap b
  post := fun _ rb' =>
    CustomHeaderAt rb'.x0 dataPtr vtablePtr
      (pl.atomAddr rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawDNtNtCs2kXltWtc1W_4core5error5ErrorNtNtB1h_6marker4SendNtB1N_4SyncEL_EB8Atom.id)
      (pl.atomAddr rINvNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box12drop_box_rawNtNtNtCs2kXltWtc1W_4core2io5error6CustomEB8Atom.id)
      kind ∗
    ops.Block rb'.x0 40 ∗
    ops.Heap (ops.afterAlloc b 40)

#derive_abi_frames customOwnerFromBoxSpec

private theorem split_uninit_40 (p : BitVec 64) :
    ptsToUninit p 40 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 8 ∗ ptsToUninit (p + 32#64) 1 ∗ ptsToUninit (p + 33#64) 7) := by
  have s1 := ptsToUninit_add (addr := p) (m := 8) (n := 32) (by decide)
  have s2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 24) (by decide)
  have s3 := ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 16) (by decide)
  have s4 := ptsToUninit_add (addr := p + 24#64) (m := 8) (n := 8) (by decide)
  have s5 := ptsToUninit_add (addr := p + 32#64) (m := 1) (n := 7) (by decide)
  have a16 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  have a24 : (p + 16#64) + 8#64 = p + 24#64 := by bv_omega
  have a32 : (p + 24#64) + 8#64 = p + 32#64 := by bv_omega
  have a33 : (p + 32#64) + 1#64 = p + 33#64 := by bv_omega
  rw [a33] at s5; rw [a32, s5] at s4; rw [a24, s4] at s3; rw [a16, s3] at s2; rw [s2] at s1
  exact s1

private theorem split_uninit_40_q (p : BitVec 64) :
    ptsToUninit p 40 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 8) := by
  have s1 := ptsToUninit_add (addr := p) (m := 16) (n := 24) (by decide)
  have s2 := ptsToUninit_add (addr := p + 16#64) (m := 16) (n := 8) (by decide)
  have a32 : (p + 16#64) + 16#64 = p + 32#64 := by bv_omega
  rw [a32] at s2; rw [s2] at s1; exact s1

private theorem ptsTo_pair64 (p a b : BitVec 64) :
    (ptsTo p .full (leBytes64 a) ∗ ptsTo (p + 8#64) .full (leBytes64 b)) =
      ptsTo p .full (leBytes64 a ++ leBytes64 b) := by
  have hlen : (leBytes64 a).length + (leBytes64 b).length ≤ 2 ^ 64 := by simp [leBytes64]
  simpa [leBytes64] using (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) hlen).symm

private theorem ptsTo_byte_pad7 (p : BitVec 64) (k : BitVec 8) (pad7 : List (BitVec 8))
    (h7 : pad7.length = 7) :
    (ptsTo p .full [k] ∗ ptsTo (p + 1#64) .full pad7) = ptsTo p .full (k :: pad7) := by
  have hlen : ([k] : List (BitVec 8)).length + pad7.length ≤ 2 ^ 64 := by simp [h7]
  simpa using (ptsTo_append (addr := p) (dq := .full) (bs1 := [k]) (bs2 := pad7) hlen).symm

theorem custom_owner_from_box_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (b : B) (kind : BitVec 8)
    (dataPtr vtablePtr : BitVec 64)
    (hOpsCtx : ctx ⊢ ops.Ctx)
    (hCode : ctx ⊢ CodeAtomLoaded rNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_boxAtom pl)
    (hVenNoAlloc : pl.veneerAt rNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_boxAtom.id 0x2c = none)
    (hVenAlloc : pl.veneerAt rNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_boxAtom.id 0x38 = none)
    (hNotUndefNoAlloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false) = false)
    (hNotUndefAlloc : pl.isUndefWeakTarget (.sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false) = false) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_boxAtom.id)
      ctx (customOwnerFromBoxSpec ops b kind dataPtr vtablePtr) := by
  let dropDynAddr := pl.atomAddr IoV4.dropBoxRawDynErrorAtom.id
  let dropCustAddr := pl.atomAddr IoV4.dropBoxRawCustomAtom.id
  let noAllocV4 (padAddr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args => match args with | [] => ptsToUninit padAddr 7 | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ pad7 : List (BitVec 8), ⌜rets = [] ∧ pad7.length = 7⌝ ∗ ptsTo padAddr .full pad7 }
  let allocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args => match args with
        | [.int .w64 sz, .int .w64 al] =>
            ⌜sz = 40#64 ∧ al = 8#64 ∧ ops.CanAlloc b 40 8⌝ ∗ ops.Heap b
        | _ => ⌜False⌝
      post := fun args rets => match args with
        | [.int .w64 sz, _] =>
            ∃ₛ ptr : BitVec 64,
              ⌜rets = [.int .w64 ptr] ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
                ptr.toNat + sz.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + sz.toNat ≤ 2 ^ 64⌝ ∗
              ptsToUninit ptr sz.toNat ∗ ops.Block ptr sz.toNat ∗ ops.Heap (ops.afterAlloc b sz.toNat)
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun sym => if sym == 0 then dropDynAddr else if sym == 1 then dropCustAddr else 0#64
      calls := fun sym cc spec =>
        (∃ padAddr : BitVec 64, sym = 2 ∧ cc = ccId_gpr 0 0 ∧ spec = noAllocV4 padAddr) ∨
        (sym = 3 ∧ cc = ccId_gpr 2 1 ∧ spec = allocV4)
      callsInd := fun _ _ _ => False }
  have hNoAllocFn : ∀ padAddr : BitVec 64, ctx ⊢ FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (V4CallSpec.toCallSpec (CallSig.c 0 0 0 .sysv) (noAllocV4 padAddr)) := fun padAddr =>
    Entails.trans hOpsCtx <|
      fnSpecAt_v4_of_abiCallOk_c (nArgs := 0) (nRets := 0) (Nat.le_refl 0)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) <|
      abiCallOk_materialize_uninit
        (spec :=
          { stackNeed := 0
            pre := fun _ => ptsToUninit padAddr 7
            post := fun _ _ =>
              ∃ₛ pad7 : List (BitVec 8),
                ⌜([] : List Val) = [] ∧ pad7.length = 7⌝ ∗ ptsTo padAddr .full pad7 })
        padAddr 7 (fun _ => emp)
        (fun _ => Entails.of_eq (sepConj_emp _).symm)
        (fun pad7 hpad7 =>
          AbiCallOk.conseq (spec := rustNoAllocShimSpec.frame (ptsTo padAddr .full pad7))
            (Nat.le_refl 0)
            (fun _ => by
              change (ptsTo padAddr .full pad7 ∗ emp) ⊢ (emp ∗ ptsTo padAddr .full pad7)
              sep_perm)
            (fun _ _ => by
              change (emp ∗ ptsTo padAddr .full pad7) ⊢
                (∃ₛ pad7' : List (BitVec 8),
                  ⌜([] : List Val) = [] ∧ pad7'.length = 7⌝ ∗ ptsTo padAddr .full pad7')
              rw [emp_sepConj]
              refine Entails.trans ?_ (sepExists_intro _ pad7)
              exact pure_sepConj_intro_left ⟨rfl, hpad7⟩ Entails.rfl)
            (ops.no_alloc_shim_ok.frame (ptsTo padAddr .full pad7)))
  have hAllocFn : ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      (V4CallSpec.toCallSpec (CallSig.c 2 1 ops.allocStackNeed .sysv) allocV4) :=
    Entails.trans hOpsCtx (fnSpecAt_v4_of_abiCallOk_c (nArgs := 2) (nRets := 1) (Nat.le_refl _)
      (fun rb => by
        change (⌜rb.x0 = 40#64 ∧ rb.x1 = 8#64 ∧ ops.CanAlloc b 40 8⌝ ∗ ops.Heap b) ⊢ _
        dsimp only [rustAllocPoolSpec]
        refine pure_sepConj_elim_left fun ⟨hsz, hal, hcan⟩ => ?_
        have hs40 : rb.x0.toNat = 40 := by rw [hsz]; decide
        have ha8 : rb.x1.toNat = 8 := by rw [hal]; decide
        exact pure_sepConj_intro_left ⟨by omega, by omega, by omega, by omega, by rw [hs40, ha8]; exact hcan⟩ Entails.rfl)
      (fun rb rb' => by
        change (⌜rb'.x0 ≠ 0#64 ∧ rb'.x0.toNat % 16 = 0 ∧ rb'.x0.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧
            rb'.x0.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit rb'.x0 rb.x0.toNat ∗
            ops.Block rb'.x0 rb.x0.toNat ∗ ops.Heap (ops.afterAlloc b rb.x0.toNat)) ⊢
          (∃ₛ ptr : BitVec 64,
            ⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 ptr] ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + rb.x0.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + rb.x0.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr rb.x0.toNat ∗ ops.Block ptr rb.x0.toNat ∗ ops.Heap (ops.afterAlloc b rb.x0.toNat))
        refine pure_sepConj_elim_left fun ⟨hnz, hal16, huva, hnw⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ rb'.x0)
        exact pure_sepConj_intro_left ⟨rfl, hnz, hal16, huva, hnw⟩ Entails.rfl)
      (ops.rust_alloc_ok b))
  have hLower := IoV4.customOwnerFromBox_lower_l2 (onExit := onExit) (pl := pl) (ctx := ctx) (envCtx := envCtx)
    0 ops.allocStackNeed hCode hVenNoAlloc hVenAlloc rfl rfl
    (fun spec h => by rcases h with ⟨padAddr, _, _, rfl⟩ | ⟨h0, _⟩; exact ⟨hNotUndefNoAlloc, hNoAllocFn padAddr⟩; cases h0)
    (fun spec h => by rcases h with ⟨_, h0, _⟩ | ⟨_, _, rfl⟩; cases h0; exact ⟨hNotUndefAlloc, hAllocFn⟩)
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args => match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2] =>
            ⌜x0.truncate 8 = kind ∧ x1 = dataPtr ∧ x2 = vtablePtr ∧ ops.CanAlloc b 40 8⌝ ∗ ops.Heap b
        | _ => ⌜False⌝
      post := fun _ rets =>
        ∃ₛ customPtr : BitVec 64,
          ⌜rets = [.int .w64 customPtr]⌝ ∗
          CustomHeaderAt customPtr dataPtr vtablePtr dropDynAddr dropCustAddr kind ∗
          ops.Block customPtr 40 ∗
          ops.Heap (ops.afterAlloc b 40) }
  have hOk : AbiCallOk onExit (pl.atomAddr IoV4.customOwnerFromBoxAtom.id) ctx
      (V4CallSpec.toAbiSpec cc3_1 (80 + Nat.max 0 ops.allocStackNeed) v4Spec) :=
    abiCallOk_of_abiLowerSoundTermNoTpidr hLower fun args ab => by
      refine v4_pre_args3 (fun x0 x1 x2 => ?_) args
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hk, hx1, hx2, hcan⟩ => ?_)
      subst hx1; subst hx2
      have hAllocaEq : allocaRes IoV4.customOwnerFromBox_l2.allocas ab =
          (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 40) := by
        change (⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 40 ∗ emp) = _
        rw [sepConj_emp]
      rw [hAllocaEq]
      refine Entails.trans (by sep_perm : _ ⊢ ⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗ (ops.Heap b ∗ ptsToUninit (ab 0) 40))
        (pure_sepConj_elim_left fun hAbNw => ?_)
      rw [split_uninit_40 (ab 0)]
      dsimp only [IoV4.customOwnerFromBox_l2, wpFnTerm]
      wp_erased_enter
      wp_erased_pure
      refine wpOps_store_uninit (w := .w8) (addr := ab 0 + 32#64) (by sep_perm) rfl ?_
      wp_erased_pure
      refine wpOps_store_uninit (w := .w64) (addr := ab 0) (by sep_perm) rfl ?_
      wp_erased_pure
      refine wpOps_store_uninit (w := .w64) (addr := ab 0 + 8#64) (by sep_perm) rfl ?_
      wp_erased_pure
      refine wpOps_store_uninit (w := .w64) (addr := ab 0 + 16#64) (by sep_perm) rfl ?_
      wp_erased_pure
      refine wpOps_store_uninit (w := .w64) (addr := ab 0 + 24#64) (by sep_perm)
        (by dsimp [envGet, Val.as64]; bv_omega) ?_
      refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := noAllocV4 (ab 0 + 33#64))
        (F := ptsTo (ab 0) .full (leBytes64 x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 x2) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 dropCustAddr) ∗
          ptsTo (ab 0 + 32#64) .full [kind] ∗ ops.Heap b)
        (Or.inl ⟨ab 0 + 33#64, rfl, rfl, rfl⟩)
        (by
          rw [hk]
          change (ptsTo (ab 0 + 24#64) .full (leBytes64 dropCustAddr) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr) ∗
            ptsTo (ab 0 + 8#64) .full (leBytes64 x2) ∗
            ptsTo (ab 0) .full (leBytes64 x1) ∗
            ptsTo (ab 0 + 32#64) .full [kind] ∗
            ops.Heap b ∗ ptsToUninit (ab 0 + 33#64) 7) ⊢
            (ptsToUninit (ab 0 + 33#64) 7 ∗
             ptsTo (ab 0) .full (leBytes64 x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 x2) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr) ∗
             ptsTo (ab 0 + 24#64) .full (leBytes64 dropCustAddr) ∗
             ptsTo (ab 0 + 32#64) .full [kind] ∗ ops.Heap b)
          sep_perm) ?_
      intro r0
      dsimp only [noAllocV4]
      refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun pad7 => ?_)
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hr0, hpad7⟩ => ?_)
      subst hr0
      wp_erased_pure
      refine wpOps_call_erased_rule arm64V4Arch envCtx _ ab _ (spec := allocV4)
        (F := ptsTo (ab 0) .full (leBytes64 x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 x2) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr) ∗
          ptsTo (ab 0 + 24#64) .full (leBytes64 dropCustAddr) ∗
          ptsTo (ab 0 + 32#64) .full [kind] ∗ ptsTo (ab 0 + 33#64) .full pad7)
        (Or.inr ⟨rfl, rfl, rfl⟩) ?_ ?_
      · dsimp only [allocV4, envGetList, envGet]
        exact Entails.trans (by sep_perm) (sepConj_mono_left _ (pure_sepConj_intro_left ⟨rfl, rfl, hcan⟩ Entails.rfl))
      · intro r1
        dsimp only [allocV4, envGetList, envGet]
        refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) (sepExists_elim fun customPtr => ?_)
        refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _)) (pure_sepConj_elim_left fun ⟨hr1, hnz, hal16, _, hnw40⟩ => ?_)
        subst hr1
        wp_erased_pure
        dsimp only [wpOps]
        have hcmp : (customPtr == 0#64) = false := beq_false_of_ne hnz
        refine wpTerm_condBr_false_erased (A := arm64V4Arch)
          (by dsimp [envGet, Val.asBool, evalCorePureOp, evalCmpPred, Val.asInt]; exact hcmp) ?_
        wp_erased_enter
        wp_erased_pure
        have hq0 : (ptsTo (ab 0) .full (leBytes64 x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 x2)) =
            ptsTo (ab 0) .full (leBytes64 x1 ++ leBytes64 x2) := ptsTo_pair64 (ab 0) x1 x2
        have hq1 : (ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr) ∗
              ptsTo (ab 0 + 24#64) .full (leBytes64 dropCustAddr)) =
            ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) := by
          have ha : (ab 0 + 16#64) + 8#64 = ab 0 + 24#64 := by bv_omega
          simpa [ha] using ptsTo_pair64 (ab 0 + 16#64) dropDynAddr dropCustAddr
        have h8 : (ptsTo (ab 0 + 32#64) .full [kind] ∗ ptsTo (ab 0 + 33#64) .full pad7) =
            ptsTo (ab 0 + 32#64) .full (kind :: pad7) := by
          have ha : (ab 0 + 32#64) + 1#64 = ab 0 + 33#64 := by bv_omega
          simpa [ha] using ptsTo_byte_pad7 (ab 0 + 32#64) kind pad7 hpad7
        have hl16a : (leBytes64 x1 ++ leBytes64 x2).length = 16 := by simp [leBytes64]
        have hl16b : (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr).length = 16 := by simp [leBytes64]
        have hl8 : (kind :: pad7).length = 8 := by simp [hpad7]
        have hMerge :
            ((ptsToUninit customPtr (40#64).toNat ∗ ops.Block customPtr (40#64).toNat ∗
              ops.Heap (ops.afterAlloc b (40#64).toNat)) ∗
             ptsTo (ab 0) .full (leBytes64 x1) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 x2) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr) ∗
             ptsTo (ab 0 + 24#64) .full (leBytes64 dropCustAddr) ∗
             ptsTo (ab 0 + 32#64) .full [kind] ∗ ptsTo (ab 0 + 33#64) .full pad7) ⊢
            (ptsTo (ab 0) .full (leBytes64 x1 ++ leBytes64 x2) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) ∗
             ptsTo (ab 0 + 32#64) .full (kind :: pad7) ∗
             ptsToUninit customPtr 40 ∗ ops.Block customPtr 40 ∗ ops.Heap (ops.afterAlloc b 40)) := by
          rw [← hq0, ← hq1, ← h8]; change _ ⊢ _; sep_perm
        refine Entails.trans hMerge ?_
        refine wpOps_load_bs (w := .w128) (addr := ab 0) (dq := .full) Entails.rfl rfl hl16a ?_
        wp_erased_pure
        refine wpOps_load_bs (w := .w128) (addr := ab 0 + 16#64) (dq := .full) (by sep_perm) rfl hl16b ?_
        wp_erased_pure
        refine wpOps_load_bs (w := .w64) (addr := ab 0 + 32#64) (dq := .full) (by sep_perm) rfl hl8 ?_
        rw [split_uninit_40_q customPtr]
        refine wpOps_store_uninit (w := .w128) (addr := customPtr) (by sep_perm) rfl ?_
        wp_erased_pure
        refine wpOps_store_uninit (w := .w128) (addr := customPtr + 16#64) (by sep_perm) rfl ?_
        wp_erased_pure
        refine wpOps_store_uninit (w := .w64) (addr := customPtr + 32#64) (by sep_perm) rfl ?_
        dsimp only [wpOps]
        refine wpTerm_ret_erased (A := arm64V4Arch) ?_
        change (ptsTo (customPtr + 32#64) .full (Val.encodeLE .w64 (Val.decodeLE .w64 (kind :: pad7))) ∗
            ptsTo (customPtr + 16#64) .full
              (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr))) ∗
            ptsTo customPtr .full (Val.encodeLE .w128 (Val.decodeLE .w128 (leBytes64 x1 ++ leBytes64 x2))) ∗
            ptsTo (ab 0 + 32#64) .full (kind :: pad7) ∗
            ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) ∗
            ptsTo (ab 0) .full (leBytes64 x1 ++ leBytes64 x2) ∗
            ops.Block customPtr 40 ∗ ops.Heap (ops.afterAlloc b 40)) ⊢
          |==> ((⌜(ab 0).toNat + 40 ≤ 2 ^ 64⌝ ∗
              ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
              ptsToUninit (ab 0 + 24#64) 8 ∗ ptsToUninit (ab 0 + 32#64) 1 ∗ ptsToUninit (ab 0 + 33#64) 7) ∗
            v4Spec.post args [Val.int .w64 customPtr])
        rw [Val.encodeLE_decodeLE .w128 hl16a, Val.encodeLE_decodeLE .w128 hl16b,
          Val.encodeLE_decodeLE .w64 hl8, ← split_uninit_40 (ab 0)]
        have hRecStk :
            (ptsTo (ab 0) .full (leBytes64 x1 ++ leBytes64 x2) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) ∗
             ptsTo (ab 0 + 32#64) .full (kind :: pad7)) ⊢
            |==> ptsToUninit (ab 0) 40 := by
          have r1 := ptsTo_uninit_of_full (ab 0) (leBytes64 x1 ++ leBytes64 x2)
          have r2 := ptsTo_uninit_of_full (ab 0 + 16#64) (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr)
          have r3 := ptsTo_uninit_of_full (ab 0 + 32#64) (kind :: pad7)
          rw [hl16a] at r1; rw [hl16b] at r2; rw [hl8] at r3
          refine Entails.trans (sepConj_mono r1 (sepConj_mono r2 r3)) ?_
          refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
          refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
          rw [split_uninit_40_q (ab 0)]; sep_perm
        have hSplitOut :
            (ptsTo customPtr .full (leBytes64 x1 ++ leBytes64 x2) ∗
             ptsTo (customPtr + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) ∗
             ptsTo (customPtr + 32#64) .full (kind :: pad7)) ⊢
            |==> CustomHeaderAt customPtr x1 x2 dropDynAddr dropCustAddr kind := by
          rw [← ptsTo_pair64 customPtr x1 x2]
          have ha1 : (customPtr + 16#64) + 8#64 = customPtr + 24#64 := by bv_omega
          have ha2 : (customPtr + 32#64) + 1#64 = customPtr + 33#64 := by bv_omega
          have hq1c : (ptsTo (customPtr + 16#64) .full (leBytes64 dropDynAddr) ∗
                ptsTo (customPtr + 24#64) .full (leBytes64 dropCustAddr)) =
              ptsTo (customPtr + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) := by
            simpa [ha1] using ptsTo_pair64 (customPtr + 16#64) dropDynAddr dropCustAddr
          have h8c : (ptsTo (customPtr + 32#64) .full [kind] ∗ ptsTo (customPtr + 33#64) .full pad7) =
              ptsTo (customPtr + 32#64) .full (kind :: pad7) := by
            simpa [ha2] using ptsTo_byte_pad7 (customPtr + 32#64) kind pad7 hpad7
          rw [← hq1c, ← h8c]
          have rp7 : ptsTo (customPtr + 33#64) .full pad7 ⊢ |==> ptsToUninit (customPtr + 33#64) 7 := by
            simpa [hpad7] using ptsTo_uninit_of_full (customPtr + 33#64) pad7
          refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono_left _ rp7) (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)))
          unfold CustomHeaderAt
          exact pure_sepConj_intro_left ⟨hnz, by omega, hnw40⟩ (by sep_perm)
        refine Entails.trans (by sep_perm : _ ⊢
            (ptsTo (ab 0) .full (leBytes64 x1 ++ leBytes64 x2) ∗
             ptsTo (ab 0 + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) ∗
             ptsTo (ab 0 + 32#64) .full (kind :: pad7)) ∗
            (ptsTo customPtr .full (leBytes64 x1 ++ leBytes64 x2) ∗
             ptsTo (customPtr + 16#64) .full (leBytes64 dropDynAddr ++ leBytes64 dropCustAddr) ∗
             ptsTo (customPtr + 32#64) .full (kind :: pad7)) ∗
            (ops.Block customPtr 40 ∗ ops.Heap (ops.afterAlloc b 40))) ?_
        refine Entails.trans (sepConj_mono hRecStk (sepConj_mono hSplitOut (bupd_intro _))) ?_
        refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
        refine sepConj_mono (pure_sepConj_intro_left hAbNw Entails.rfl)
          (Entails.trans ?_ (sepExists_intro _ customPtr))
        exact pure_sepConj_intro_left rfl (by sep_perm)
  exact AbiCallOk.conseq
    (spec := V4CallSpec.toAbiSpec cc3_1 (80 + Nat.max 0 ops.allocStackNeed) v4Spec)
    (by dsimp [V4CallSpec.toAbiSpec, customOwnerFromBoxSpec]; simp) (fun _ => Entails.rfl) (fun _ rb' => by
      change (∃ₛ customPtr : BitVec 64,
        ⌜([Val.int .w64 rb'.x0] : List Val) = [Val.int .w64 customPtr]⌝ ∗
        CustomHeaderAt customPtr dataPtr vtablePtr dropDynAddr dropCustAddr kind ∗
        ops.Block customPtr 40 ∗ ops.Heap (ops.afterAlloc b 40)) ⊢ _
      refine sepExists_elim fun customPtr => pure_sepConj_elim_left fun hret => ?_
      have hEq : customPtr = rb'.x0 := by simpa using hret.symm
      subst hEq; exact Entails.rfl)
    hOk

#derive_fn_specs sym "_RNvNtNtCshlmZ2E5RoO1_5alloc2io5error21custom_owner_from_box"
  from custom_owner_from_box_atom_ok as custom_owner_from_box_sym_ok

end VerifiedLibraries.RustStd

end
