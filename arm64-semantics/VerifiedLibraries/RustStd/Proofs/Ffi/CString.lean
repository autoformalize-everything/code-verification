/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.MemchrPure
public import VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Base
public import VerifiedLibraries.RustStd.Proofs.Fmt.MemchrAligned
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates
import VerifiedLibraries.RustStd.Proofs.Ffi.CStringV4

/-!
# `CStr` & `CString` Proofs (`VerifiedLibraries.RustStd.Proofs.Ffi.CString`)

ProofLib V4 verification of `core::ffi::c_str::CStr` and `alloc::ffi::c_str::CString`:
1. **Representations**: `RustCStrAt`, `RustCStringAt`, `RustCStringOkAt`, and `RustCStringResultAt`
   (32-byte `Result<CString, NulError>` `sret` layout plus 24-byte `Ok` corollary for NUL-free
   inputs).
2. **`CStr::to_str`**: `cstrToStrSpec`, `cstrToStrValidSpec`, and `@[fn_spec]` registration for
   `_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_str`.
3. **`alloc_cstring` `RawVecInner::finish_grow`**: zero-duplication transfer from
   `VerifiedLibraries.RustStd.Proofs.Alloc.DoReserveAlloc` via `codeAtomLoaded_branch26_map_eq`.
4. **`CString::__from_vec_unchecked`**: exact-capacity (`cap = len + 1`, zero allocation calls)
   and pool-polymorphic growth (`cap = len`, both fresh `len = 0` and realloc `len ≥ 1`) specs,
   plus `@[fn_spec]` registration for
   `_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked`.
5. **`CString::new::{<&str>, <&[u8]>}::spec_new_impl`**: pool-polymorphic 32-byte
   `Result<CString, NulError>` and NUL-free 24-byte `Ok` contracts across `len = 0`,
   `1 ≤ len ≤ 15` scalar scan, and `len > 15` `memchr_aligned`, plus zero-duplication transfer
   to `<&[u8]>::spec_new_impl` and `@[fn_spec]` registration for both symbols.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.Mallocng
open VerifiedLibraries.MuslRust

/-! ## 1. `CStr` / `CString` Representations & Pure Helpers -/

/-- Borrowed `core::ffi::CStr` representation: NUL-free interior byte slice `bs` followed by a
    terminating `0#8` byte at `ptr + bs.length`, with total length `< 2^63`. -/
@[expose] def RustCStrAt (dq : Dfrac) (ptr : BitVec 64) (bs : List (BitVec 8)) : SepProp :=
  ⌜0#8 ∉ bs ∧ bs.length + 1 < 2 ^ 63⌝ ∗ ptsTo ptr dq (bs ++ [0#8])

/-- Owned `alloc::ffi::CString` representation backed by allocator block token `block`:
    NUL-free interior bytes `bs` plus trailing NUL byte in a 16-byte-aligned heap allocation of
    size `bs.length + 1 ≤ maxReq`. -/
@[expose] def RustCStringAt (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ⌜0#8 ∉ bs ∧
    bs.length + 1 ≤ maxReq ∧
    ptr ≠ 0#64 ∧
    ptr.toNat % 16 = 0 ∧
    ptr.toNat + (bs.length + 1) < 2 ^ 63⌝ ∗
  ptsTo ptr .full (bs ++ [0#8]) ∗
  block ptr (bs.length + 1)

/-- 24-byte `Ok(CString)` `sret` representation for NUL-free `CString::new` callers
    (`[sret] = 0xffffffffffffffff`, `[sret + 8] = cstrPtr`, `[sret + 16] = bs.length + 1`;
    bytes `[sret + 24 .. sret + 32)` are untouched). -/
@[expose] def RustCStringOkAt (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  ∃ₛ cstrPtr : BitVec 64,
    ptsToU64 sret .full 0xffffffffffffffff#64 ∗
    ptsToU64 (sret + 8#64) .full cstrPtr ∗
    ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
    RustCStringAt block cstrPtr bs maxReq

/-- 32-byte `Result<CString, NulError>` `sret` representation returned by `CString::new`:
    - `Pure.findFirstByte bs 0#8 = none`: `Ok(CString)` in `[sret .. sret + 24)` with
      `[sret + 24 .. sret + 32)` left uninitialized;
    - `Pure.findFirstByte bs 0#8 = some nulIdx`: `Err(NulError)` carrying the allocated `Vec<u8>`
      triple `(cap = bs.length + 1, ptr = bufPtr, len = bs.length)` at `[sret .. sret + 24)` and
      `nulIdx` at `[sret + 24]`. -/
@[expose] def RustCStringResultAt (block : BitVec 64 → Nat → SepProp) (sret : BitVec 64)
    (bs : List (BitVec 8)) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : SepProp :=
  Option.casesOn (Pure.findFirstByte bs 0#8)
    (∃ₛ cstrPtr : BitVec 64,
      ptsToU64 sret .full 0xffffffffffffffff#64 ∗
      ptsToU64 (sret + 8#64) .full cstrPtr ∗
      ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
      ptsToUninit (sret + 24#64) 8 ∗
      RustCStringAt block cstrPtr bs maxReq)
    (fun nulIdx =>
      ∃ₛ bufPtr : BitVec 64,
        ptsToU64 sret .full (BitVec.ofNat 64 (bs.length + 1)) ∗
        ptsToU64 (sret + 8#64) .full bufPtr ∗
        ptsToU64 (sret + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (sret + 24#64) .full (BitVec.ofNat 64 nulIdx) ∗
        ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
        block bufPtr (bs.length + 1))

theorem findFirstByte_eq_none_iff_not_mem (bs : List (BitVec 8)) (needle : BitVec 8) :
    Pure.findFirstByte bs needle = none ↔ needle ∉ bs := by
  constructor
  · intro hnone hmem
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hmem
    exact Pure.findFirstByte_none_props hnone i hi hget
  · intro hnotmem
    cases h : Pure.findFirstByte bs needle with
    | none => rfl
    | some idx =>
      obtain ⟨hlt, hget, _⟩ := Pure.findFirstByte_some_props h
      exact False.elim (hnotmem (hget ▸ List.getElem_mem hlt))

theorem RustCStringAt.to_cstrAt {block : BitVec 64 → Nat → SepProp} {ptr : BitVec 64}
    {bs : List (BitVec 8)} {maxReq : Nat} :
    RustCStringAt block ptr bs maxReq ⊢ RustCStrAt .full ptr bs ∗ block ptr (bs.length + 1) := by
  unfold RustCStringAt RustCStrAt
  refine pure_sepConj_elim_left fun ⟨hno, _, _, _, hlt⟩ => ?_
  have hlen : bs.length + 1 < 2 ^ 63 := by omega
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hno, hlen⟩ Entails.rfl))
  sep_perm

theorem RustCStringResultAt.of_no_nul {block : BitVec 64 → Nat → SepProp} {sret : BitVec 64}
    {bs : List (BitVec 8)} {maxReq : Nat} (hno : 0#8 ∉ bs) :
    (RustCStringOkAt block sret bs maxReq ∗ ptsToUninit (sret + 24#64) 8) ⊢
      RustCStringResultAt block sret bs maxReq := by
  unfold RustCStringResultAt RustCStringOkAt
  rw [(findFirstByte_eq_none_iff_not_mem bs 0#8).mpr hno]
  dsimp only
  refine Entails.trans (Entails.of_eq (sepExists_sepConj_left _ _)) ?_
  refine sepExists_mono fun cstrPtr => ?_
  sep_perm

private theorem ptsToUninit_split_24_cstr (p : BitVec 64) :
    ptsToUninit p 24 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := p) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 8) (by decide)
  have h16 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  rw [h16] at h2
  simpa [h2] using h1

private theorem reclaim_24_cstr (p a b c : BitVec 64) :
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗ ptsToU64 (p + 16#64) .full c) ⊢
      |==> ptsToUninit p 24 := by
  rw [ptsToUninit_split_24_cstr p]
  have h1 : ptsToU64 p .full a ⊢ |==> ptsToUninit p 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full p (leBytes64 a)
  have h2 : ptsToU64 (p + 8#64) .full b ⊢ |==> ptsToUninit (p + 8#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 8#64) (leBytes64 b)
  have h3 : ptsToU64 (p + 16#64) .full c ⊢ |==> ptsToUninit (p + 16#64) 8 := by
    simpa [ptsToU64, leBytes64] using ptsTo_uninit_of_full (p + 16#64) (leBytes64 c)
  refine Entails.trans (sepConj_mono h1 (sepConj_mono h2 h3)) ?_
  refine Entails.trans (sepConj_mono_right _ (bupd_sepConj _ _)) ?_
  exact bupd_sepConj _ _

private theorem ptsTo_append_nul {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hlen : bs.length + 1 ≤ 2 ^ 64) :
    ptsTo ptr dq (bs ++ [0#8]) =
      (ptsTo ptr dq bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) dq [0#8]) := by
  have hsum : bs.length + ([0#8] : List (BitVec 8)).length ≤ 2 ^ 64 := by simpa using hlen
  exact ptsTo_append hsum

private theorem bv64_ofNat_add_one_sub_one {n : Nat} (_hn : n + 1 < 2 ^ 63) :
    BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
  bv_omega

private theorem bv64_ofNat_add_one {n : Nat} (_hn : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := by
  bv_omega

/-! ## 2. `core::ffi::c_str::CStr::to_str` (`8` B, `ccSret2`) -/

/-- AAPCS64 contract for `core::ffi::c_str::CStr::to_str(&self) -> Result<&str, Utf8Error>`:
    takes fat pointer `(ptr, bs.length + 1)` in `(x0, x1)` and 24-byte `sret` in `x8`, validates
    the interior bytes `bs` via `core::str::converts::from_utf8`, and preserves `RustCStrAt`
    (including the trailing NUL byte). -/
@[expose] def cstrToStrSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜rb.x0 = ptr ∧
      rb.x1 = BitVec.ofNat 64 (bs.length + 1) ∧
      ptr.toNat + (bs.length + 1) ≤ 2 ^ 64 ∧
      rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
    RustCStrAt dq ptr bs ∗
    ptsToUninit rb.x8 24
  post := fun rb _ =>
    RustCStrAt dq ptr bs ∗
    Utf8RetAt rb.x8 ptr bs

#derive_abi_frames cstrToStrSpec

/-- Convenience `CStr::to_str` contract specialized to valid UTF-8 inputs (`Pure.isUtf8 bs = true`),
    exposing the `Ok(&str)` `sret` triple directly without case-splitting on `Utf8RetAt`. -/
@[expose] def cstrToStrValidSpec (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    AbiSpec where
  stackNeed := 0
  pre := fun rb =>
    ⌜Pure.isUtf8 bs = true ∧
      rb.x0 = ptr ∧
      rb.x1 = BitVec.ofNat 64 (bs.length + 1) ∧
      ptr.toNat + (bs.length + 1) ≤ 2 ^ 64 ∧
      rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
    RustCStrAt dq ptr bs ∗
    ptsToUninit rb.x8 24
  post := fun rb _ =>
    RustCStrAt dq ptr bs ∗
    ptsToU64 rb.x8 .full 0#64 ∗
    ptsTo (rb.x8 + 8#64) .full (leBytes64 ptr ++ leBytes64 (BitVec.ofNat 64 bs.length))

#derive_abi_frames cstrToStrValidSpec

private def evalPureOps (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) :
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) →
      List ProofLib.V4.Val → List ProofLib.V4.Val
  | [], env => env
  | (pop, args) :: rest, env =>
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env)

private theorem evalPureOps_nil (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls [] env = env := rfl

private theorem evalPureOps_step (symAddr : ProofLib.V4.SymId → BitVec 64)
    (ab : ProofLib.V4.AllocaId → BitVec 64) (tls : BitVec 64)
    (pop : ProofLib.V4.CorePureOp) (args : List ProofLib.V4.VarId)
    (rest : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)) (env : List ProofLib.V4.Val) :
    evalPureOps symAddr ab tls ((pop, args) :: rest) env =
      evalPureOps symAddr ab tls rest
        (ProofLib.V4.evalCorePureOp symAddr ab tls pop (ProofLib.V4.envGetList env args) :: env) := rfl

private def splitPureOps : List ProofLib.V4.Op →
    List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId) × List ProofLib.V4.Op
  | .pure pop args :: rest =>
      match splitPureOps rest with
      | (ps, tl) => ((pop, args) :: ps, tl)
  | ops => ([], ops)

private theorem wpOps_skipPure {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx}
    {cfg : ProofLib.Arm64.V4.Arm64CallCfg} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {ops : List ProofLib.V4.Op}
    {pures : List (ProofLib.V4.CorePureOp × List ProofLib.V4.VarId)}
    {rest : List ProofLib.V4.Op} {env : List ProofLib.V4.Val}
    {k : List ProofLib.V4.Val → SepProp} {P : SepProp}
    (hSplit : splitPureOps ops = (pures, rest))
    (hCont : ∀ env', env' = evalPureOps envCtx.symAddr ab cfg.tlsBase pures env →
      P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env' k) :
    P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  induction ops generalizing pures env with
  | nil =>
      simp only [splitPureOps, Prod.mk.injEq] at hSplit
      rcases hSplit with ⟨rfl, rfl⟩
      exact hCont env rfl
  | cons op tl ih =>
      cases op with
      | pure pop args =>
          simp only [splitPureOps] at hSplit
          rcases hTl : splitPureOps tl with ⟨ps', rest'⟩
          rw [hTl] at hSplit
          injection hSplit with hp hr
          subst hp; subst hr
          exact ProofLib.V4.Tactics.wpOps_pure_erased_step ProofLib.Arm64.V4.arm64V4Arch
            envCtx cfg ab onExit (ih hTl (fun env' h => hCont env' h))
      | _ =>
          simp only [splitPureOps, Prod.mk.injEq] at hSplit
          rcases hSplit with ⟨rfl, rfl⟩
          exact hCont env rfl

private theorem wpBlockTerm_step_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (fn : ProofLib.V4.V4Fn) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (post tailPost : List ProofLib.V4.Val → SepProp)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (bid : ProofLib.V4.BlockId) (blk : ProofLib.V4.V4Block) (args : List ProofLib.V4.Val)
    (hBlk : fn.blocks[bid]? = some blk) (P : SepProp)
    (hCont : P ⊢ ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit blk.ops args.reverse
      (fun env => ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid
        (ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env)) :
    P ⊢ ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg fn ab post tailPost onExit bid args :=
  ProofLib.V4.Tactics.wpBlockTerm_enter_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hBlk hCont

private theorem wpOps_cons_load_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : bs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr dq bs) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
        (ProofLib.V4.Val.decodeLE w bs :: env) k) :
    (ptsTo addr dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.load w addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := dq) (bs := bs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr dq bs) ∗ F ⊢
      ⌜addr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleImmut dq addr bs
  rw [← memStateSingleImmut_interp_eq dq addr bs]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl hNoWrap (memStateSingleImmut_wellSized dq addr bs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal w ⟨0, 0, w.bytes⟩ = ProofLib.V4.Val.decodeLE w bs := by
    simp only [st, ProofLib.V4.Shallow.MemState.loadVal, ProofLib.V4.Shallow.MemState.readSlice,
      memStateSingleImmut, memStateOfEntries, List.getElem?_cons_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq hLen)]
  rw [hVal]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

private theorem wpOps_cons_load_ro_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (off : Nat)
    (slice : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = ptr + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ bs.length)
    (hSlice : AtomSep.Pure.readSlice bs off w.bytes = slice)
    (hRest : (ptsTo ptr dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
        (ProofLib.V4.Val.decodeLE w slice :: env) k) :
    (ptsTo ptr dq bs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.load w addrVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := ptr) (dq := dq) (bs := bs))) ?_
  refine Entails.trans (by sep_perm : (⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ptsTo ptr dq bs) ∗ F ⊢
      ⌜ptr.toNat + bs.length ≤ 2 ^ 64⌝ ∗ (ptsTo ptr dq bs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleImmut dq ptr bs
  rw [← memStateSingleImmut_interp_eq dq ptr bs]
  refine wpOps_cons_load_shallow_off_erased (st := st) (oid := 0) (off := off)
    rfl hNoWrap (memStateSingleImmut_wellSized dq ptr bs) hAddr hBnd ?_
  rw [memStateSingleImmut_interp_eq]
  have hVal : st.loadVal w ⟨0, off, w.bytes⟩ = ProofLib.V4.Val.decodeLE w slice := by
    simp only [st, ProofLib.V4.Shallow.MemState.loadVal, ProofLib.V4.Shallow.MemState.readSlice,
      memStateSingleImmut, memStateOfEntries, List.getElem?_cons_zero]
    rw [← hSlice]; rfl
  rw [hVal]
  exact hRest

private theorem wpOps_cons_store_full_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp)
    (addr : BitVec 64) (oldBs : List (BitVec 8))
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hLen : oldBs.length = w.bytes)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsTo addr .full oldBs ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  refine Entails.trans (sepConj_mono_left F (ProofLib.Arm64.V4.Bridges.shallow_ptsTo_noWrap (addr := addr) (dq := .full) (bs := oldBs))) ?_
  refine Entails.trans (by sep_perm : (⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ ptsTo addr .full oldBs) ∗ F ⊢
      ⌜addr.toNat + oldBs.length ≤ 2 ^ 64⌝ ∗ (ptsTo addr .full oldBs ∗ F)) ?_
  refine pure_sepConj_elim_left fun hNoWrap => ?_
  let st := memStateSingleMut addr oldBs
  rw [← memStateSingleMut_interp_eq addr oldBs]
  refine wpOps_cons_store_shallow_off_erased (st := st) (oid := 0) (off := 0)
    rfl rfl hNoWrap (memStateSingleMut_wellSized addr oldBs) (by rw [hAddr]; simp) (by simp [hLen]) ?_
  have hNew : ProofLib.V4.Shallow.interp (L := ProofLib.Arm64.V4.arm64V4Arch.logic)
      (st.storeVal w ⟨0, 0, w.bytes⟩ (ProofLib.V4.envGet env valVar)) =
      ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar)) := by
    change (ptsTo addr .full (List.take 0 oldBs ++
      ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar) ++
      List.drop (0 + w.bytes) oldBs) ∗ emp) = _
    simp only [List.take_zero, List.nil_append, Nat.zero_add,
      List.drop_eq_nil_of_le (Nat.le_of_eq hLen), List.append_nil, sepConj_emp]
  rw [hNew]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest

private theorem wpOps_cons_store_uninit_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (w : ProofLib.V4.MemW) (addrVar valVar : ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (F : SepProp) (addr : BitVec 64) {n : Nat}
    (hAddr : (ProofLib.V4.envGet env addrVar).as64 = addr)
    (hRest : (F ∗ ptsTo addr .full (ProofLib.V4.Val.encodeLE w (ProofLib.V4.envGet env valVar))) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest env k)
    (hn : n = w.bytes := by rfl) :
    (ptsToUninit addr n ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.store w addrVar valVar :: rest) env k := by
  subst hn
  exact ProofLib.V4.Tactics.wpOps_store_uninit_erased (A := ProofLib.Arm64.V4.arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hRest)

private theorem wpOps_cons_call_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (cfg : ProofLib.Arm64.V4.Arm64CallCfg) (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId) (argVars : List ProofLib.V4.VarId)
    (rest : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp)
    (spec : ProofLib.V4.V4CallSpec SepProp) (F : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hCont : ∀ retVals : List ProofLib.V4.Val,
      (F ∗ spec.post (ProofLib.V4.envGetList env argVars) retVals) ⊢
        ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit rest
          (retVals.reverse ++ env) k) :
    (spec.pre (ProofLib.V4.envGetList env argVars) ∗ F) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit
        (ProofLib.V4.Op.call sym cc argVars :: rest) env k :=
  ProofLib.V4.Tactics.wpOps_call_erased_rule ProofLib.Arm64.V4.arm64V4Arch envCtx cfg ab onExit
    hCall (Entails.refl _) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hCont retVals))

private theorem wpTerm_tailCall_erased (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx)
    (bid : ProofLib.V4.BlockId)
    (jump : ProofLib.V4.BlockId → List ProofLib.V4.Val → SepProp)
    (post tailPost : List ProofLib.V4.Val → SepProp)
    (sym : ProofLib.V4.SymId) (cc : ProofLib.V4.CallConvId)
    (argVars : List ProofLib.V4.VarId) (env : List ProofLib.V4.Val)
    (spec : ProofLib.V4.V4CallSpec SepProp) (F : SepProp)
    (hCall : envCtx.calls sym cc spec)
    (hCont : ∀ retVals : List ProofLib.V4.Val,
      (F ∗ spec.post (ProofLib.V4.envGetList env argVars) retVals) ⊢ tailPost retVals) :
    (spec.pre (ProofLib.V4.envGetList env argVars) ∗ F) ⊢
      ProofLib.V4.wpTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx bid jump post tailPost
        (ProofLib.V4.Term.tailCall sym cc argVars) env :=
  ProofLib.V4.Tactics.wpTerm_tailCall_erased (A := ProofLib.Arm64.V4.arm64V4Arch)
    hCall (Entails.refl _) (fun retVals => Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hCont retVals))

/-- ProofLib V4 verification of `core::ffi::c_str::CStr::to_str` (`8` B tail-call wrapper
    `sub x1, x1, #1; b from_utf8`). -/
theorem cstr_to_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_strAtom pl)
    (hven : pl.veneerAt
      rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_strAtom.id 0x4 = none)
    (hfromUtf8 : AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8")
      ctx (fromUtf8Spec ptr dq bs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_strAtom.id)
      ctx (cstrToStrSpec ptr dq bs) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
    VerifiedLibraries.RustStd.FfiV4 in
  let fromUtf8V4 : V4CallSpec SepProp :=
    { cc := ccId_sret 2
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x8] =>
          ⌜bs.length < 2 ^ 63 ∧ x0 = ptr ∧ x1 = BitVec.ofNat 64 bs.length ∧
            ptr.toNat + bs.length ≤ 2 ^ 64 ∧ x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
          ptsTo ptr dq bs ∗ ptsToUninit x8 24
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 _, .int .w64 _, .int .w64 x8], [] =>
          ptsTo ptr dq bs ∗ Utf8RetAt x8 ptr bs
        | _, _ => ⌜False⌝ }
  let toStrV4 : V4CallSpec SepProp :=
    { cc := ccId_sret 2
      pre := fun args =>
        match args with
        | [v0, v1, v2] =>
          match v0, v1, v2 with
          | .int .w64 x0, .int .w64 x1, .int .w64 x8 =>
            ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 (bs.length + 1) ∧
              ptr.toNat + (bs.length + 1) ≤ 2 ^ 64 ∧ x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
            RustCStrAt dq ptr bs ∗ ptsToUninit x8 24
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 _, .int .w64 _, .int .w64 x8], [] =>
          RustCStrAt dq ptr bs ∗ Utf8RetAt x8 ptr bs
        | _, _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 0 ∧ ccId = ccId_sret 2 ∧ spec = fromUtf8V4
      callsInd := fun _ _ _ => False }
  have hFromUtf8Fn :
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
        (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8")
        (V4CallSpec.toCallSpec (aapcs64SretCallSig 2 0 .sysv) fromUtf8V4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := ccSret2) (stackNeed := 0)
      (callConvToCallSig?_ccSret2 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hfromUtf8
  have hLower := cstrToStr_lower_l2 (envCtx := envCtx) hcode hven
    (fun _ ⟨_, _, hEq⟩ => hEq ▸ hFromUtf8Fn)
  refine abiCallOk_of_v4_noTpidr (v4Spec := toStrV4)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun args ab => ?_)
  dsimp only [toStrV4, allocaRes, cstrToStr_l2, wpFnTerm]
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · cases v0 with
    | int w0 x0 => cases w0 with
      | w64 =>
        cases v1 with
        | int w1 x1 => cases w1 with
          | w64 =>
            cases v2 with
            | int w2 x8 => cases w2 with
              | w64 =>
                dsimp only
                unfold RustCStrAt
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ⌜x0 = ptr ∧ x1 = BitVec.ofNat 64 (bs.length + 1) ∧
                      ptr.toNat + (bs.length + 1) ≤ 2 ^ 64 ∧ x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
                    ⌜0#8 ∉ bs ∧ bs.length + 1 < 2 ^ 63⌝ ∗
                    ptsTo ptr dq (bs ++ [0#8]) ∗ ptsToUninit x8 24) ?_
                refine pure_sepConj_elim_left fun ⟨hx0, hx1, hptr_bnd, hsret_bnd⟩ => ?_
                refine pure_sepConj_elim_left fun ⟨hno_nul, hlen63⟩ => ?_
                subst x0; subst hx1
                rw [ptsTo_append_nul (by omega)]
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have hArgs : envGetList env0 [4, 0, 2] =
                    [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 x8] := by
                  subst hEnv0
                  simp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList,
                    envGet, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
                    List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte]
                  rw [bv64_ofNat_add_one_sub_one hlen63]
                refine Entails.trans
                  (Q := fromUtf8V4.pre (envGetList env0 [4, 0, 2]) ∗
                    ptsTo (ptr + BitVec.ofNat 64 bs.length) dq [0#8]) ?_ ?_
                · rw [hArgs]; dsimp only [fromUtf8V4]
                  refine Entails.trans
                    (by sep_perm : _ ⊢
                      (ptsTo ptr dq bs ∗ ptsToUninit x8 24) ∗
                      ptsTo (ptr + BitVec.ofNat 64 bs.length) dq [0#8]) ?_
                  exact sepConj_mono_left _ (pure_sepConj_intro_left
                    ⟨by omega, rfl, rfl, by omega, hsret_bnd⟩ Entails.rfl)
                · refine wpTerm_tailCall_erased _ _ _ _ _ _ _ _ _ fromUtf8V4 _
                    ⟨rfl, rfl, rfl⟩ fun retVals => ?_
                  rw [hArgs]
                  rcases retVals with _ | _
                  · dsimp only [fromUtf8V4, toStrV4]
                    refine Entails.trans ?_ (bupd_intro _)
                    refine Entails.trans ?_ (Entails.of_eq (emp_sepConj _).symm)
                    refine Entails.trans
                      (by sep_perm : _ ⊢
                        (ptsTo ptr dq bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) dq [0#8]) ∗
                        Utf8RetAt x8 ptr bs) ?_
                    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hno_nul, hlen63⟩ Entails.rfl)
                  · dsimp only [fromUtf8V4]
                    exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
              | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

/-- Convenience valid-UTF-8 corollary of `cstr_to_str_atom_ok`. -/
theorem cstr_to_str_valid_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (ptr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_strAtom pl)
    (hven : pl.veneerAt
      rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_strAtom.id 0x4 = none)
    (hfromUtf8 : AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core3str8converts9from_utf8")
      ctx (fromUtf8Spec ptr dq bs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_strAtom.id)
      ctx (cstrToStrValidSpec ptr dq bs) := by
  refine AbiCallOk.of_exact_stack fun rb hsp => ?_
  dsimp only [cstrToStrValidSpec]
  refine Reaches.mono_pre
    (by sep_perm : _ ⊢
      ⌜Pure.isUtf8 bs = true ∧ rb.x0 = ptr ∧ rb.x1 = BitVec.ofNat 64 (bs.length + 1) ∧
        ptr.toNat + (bs.length + 1) ≤ 2 ^ 64 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 0 ∗ RustCStrAt dq ptr bs ∗ ptsToUninit rb.x8 24)) ?_
  refine Reaches.pure_left fun ⟨hutf8, hx0, hx1, hptr, hsret⟩ => ?_
  have hcall := cstr_to_str_atom_ok ptr dq bs hcode hven hfromUtf8 rb 0 hsp (Nat.le_refl _)
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
  · dsimp only [cstrToStrSpec]
    refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (pure_sepConj_intro_left ⟨hx0, hx1, hptr, hsret⟩ Entails.rfl))))
    sep_perm
  · intro _
    dsimp only [cstrToStrSpec]
    refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
    refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
    refine sepConj_mono_right _ ?_
    unfold Utf8RetAt
    refine sepOr_elim ?_ ?_
    · exact pure_sepConj_elim_left fun _ => Entails.rfl
    · refine sepExists_elim fun idx => pure_sepConj_elim_left fun herr => ?_
      have hbad : Pure.isUtf8 bs = false := herr.isUtf8_false
      rw [hutf8] at hbad; cases hbad

#derive_fn_specs sym "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_str"
  from cstr_to_str_atom_ok as cstr_to_str_sym_ok

#derive_fn_specs sym "_RNvMs3_NtNtCs2kXltWtc1W_4core3ffi5c_strNtB5_4CStr6to_str"
  from cstr_to_str_valid_atom_ok as cstr_to_str_valid_sym_ok

/-! ## 3. Zero-Duplication Transfer for `alloc_cstring:0` (`finish_growB7`) -/

private def remapAtomIdPl (pl : LinkPlacement) (srcId dstId : AtomId) : LinkPlacement :=
  { pl with
    atomAddr := fun aid => if aid = dstId then pl.atomAddr srcId else pl.atomAddr aid
    veneerAt := fun aid off => if aid = dstId then none else pl.veneerAt aid off }

private theorem allocCstringFinishGrow_loaded_eq (pl : LinkPlacement)
    (hven : ∀ off,
      pl.veneerAt alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id off = none) :
    CodeAtomLoaded alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl =
      CodeAtomLoaded rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
        (remapAtomIdPl pl
          alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id
          rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) := by
  refine codeAtomLoaded_branch26_map_eq
    alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl
    (remapAtomIdPl pl
      alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) id
    (by decide) (by decide) (by simp [remapAtomIdPl])
    (by decide)
    (by
      intro r hr
      have hmem : r ∈ rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.relocs := by
        have hrel : alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.relocs =
            rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.relocs := by
          decide
        rwa [← hrel]
      have : r ∈ [
          { offset := 0x28, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
          { offset := 0x54, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
          { offset := 0x60, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;> exact Or.inl rfl)
    (by
      intro r hr
      have hmem : r ∈ rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.relocs := by
        have hrel : alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.relocs =
            rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.relocs := by
          decide
        rwa [← hrel]
      have : r ∈ [
          { offset := 0x28, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc" false, addend := 0 },
          { offset := 0x54, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
          { offset := 0x60, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, remapAtomIdPl],
               by simp [LinkPlacement.isUndefWeakTarget]⟩)
    hven (fun _ => by simp [remapAtomIdPl])

/-- Zero-duplication fresh-allocation contract for `alloc_cstring:0` (`finish_growB7`),
    transferred from `alloc_finish_grow_fresh_pool_atom_ok`. -/
theorem alloc_cstring_finish_grow_fresh_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (outPtr : BitVec 64) (allocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven : ∀ off,
      pl.veneerAt alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) ctx
      (allocFinishGrowFreshPoolSpec heapIn heapOut block canAlloc outPtr allocStackNeed) := by
  let pl' := remapAtomIdPl pl
    alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl' := by
    rwa [← allocCstringFinishGrow_loaded_eq pl hven]
  have hres := alloc_finish_grow_fresh_pool_atom_ok (pl := pl') heapIn heapOut block canAlloc
    outPtr allocStackNeed hcode' (by simp [pl', remapAtomIdPl]) (by simp [pl', remapAtomIdPl])
    hshim halloc
  simpa [pl', remapAtomIdPl] using hres

/-- Zero-duplication reallocation-growth contract for `alloc_cstring:0` (`finish_growB7`),
    transferred from `alloc_finish_grow_realloc_pool_atom_ok`. -/
theorem alloc_cstring_finish_grow_realloc_pool_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canRealloc : Nat → Nat → Nat → Prop) (outPtr oldPtr : BitVec 64)
    (bs : List (BitVec 8)) (reallocStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded
      alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hven : ∀ off,
      pl.veneerAt alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id off = none)
    (hrealloc : ∀ oldReq, AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_realloc")
      ctx (rustReallocPoolSpec heapIn (heapOut oldReq) block oldPtr bs oldReq
        (canRealloc oldReq) reallocStackNeed)) :
    AbiCallOk onExit
      (pl.atomAddr alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id) ctx
      (allocFinishGrowReallocPoolSpec heapIn heapOut block canRealloc outPtr oldPtr bs
        reallocStackNeed) := by
  let pl' := remapAtomIdPl pl
    alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id
    rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id
  have hcode' : ctx ⊢ CodeAtomLoaded
      rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl' := by
    rwa [← allocCstringFinishGrow_loaded_eq pl hven]
  have hres := alloc_finish_grow_realloc_pool_atom_ok (pl := pl') heapIn heapOut block canRealloc
    outPtr oldPtr bs reallocStackNeed hcode' (by simp [pl', remapAtomIdPl]) hrealloc
  simpa [pl', remapAtomIdPl] using hres

/-! ## 4. `alloc::ffi::c_str::CString::__from_vec_unchecked` (`324` B, `cc1_2`, `80` B frame) -/

/-- Exact-capacity contract (`cap = bs.length + 1`, zero allocation calls, `stackNeed := 80`) for
    `CString::__from_vec_unchecked(v: Vec<u8>) -> CString`: appends the trailing NUL byte at
    `[ptr + bs.length]` and returns `(ptr, bs.length + 1)` in `(x0, x1)` while preserving the
    24-byte `Vec` slot at `vecPtr` for caller reclamation. -/
@[expose] def cstringFromVecExactSpec (block : BitVec 64 → Nat → SepProp)
    (vecPtr ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 80
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧
      vecPtr.toNat + 24 ≤ 2 ^ 64 ∧
      0#8 ∉ bs ∧
      bs.length + 1 ≤ maxReq ∧
      ptr ≠ 0#64 ∧
      ptr.toNat % 16 = 0 ∧
      ptr.toNat + (bs.length + 1) < 2 ^ 63⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    ptsTo ptr .full bs ∗
    ptsToUninit (ptr + BitVec.ofNat 64 bs.length) 1 ∗
    block ptr (bs.length + 1)
  post := fun _ rb' =>
    ⌜rb'.x0 = ptr ∧ rb'.x1 = BitVec.ofNat 64 (bs.length + 1)⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
    ptsToU64 (vecPtr + 8#64) .full ptr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    RustCStringAt block ptr bs maxReq

#derive_abi_frames cstringFromVecExactSpec

/-- ProofLib V4 verification of `CString::__from_vec_unchecked` on the exact-capacity path
    (`cap = bs.length + 1`, zero allocation calls, zero veneer hypotheses, `80` B stack). -/
theorem cstring_from_vec_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (block : BitVec 64 → Nat → SepProp) (vecPtr ptr : BitVec 64) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19_from_vec_uncheckedAtom pl) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19_from_vec_uncheckedAtom.id)
      ctx (cstringFromVecExactSpec block vecPtr ptr bs maxReq) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
    VerifiedLibraries.RustStd.FfiV4 in
  let exactV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 2
      pre := fun args =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 x0 =>
            ⌜x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0#8 ∉ bs ∧
              bs.length + 1 ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + (bs.length + 1) < 2 ^ 63⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsToU64 (vecPtr + 8#64) .full ptr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) 1 ∗
            block ptr (bs.length + 1)
          | _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 r0, .int .w64 r1] =>
          ⌜r0 = ptr ∧ r1 = BitVec.ofNat 64 (bs.length + 1)⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 (vecPtr + 8#64) .full ptr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          RustCStringAt block ptr bs maxReq
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun _ _ _ => False
      callsInd := fun _ _ _ => False }
  have hLower := cstringFromVecUnchecked_lower_exact_l2 (onExit := onExit) (envCtx := envCtx) hcode
    (fun _ h => h) (fun _ h => h)
  refine abiCallOk_of_v4_noTpidr (v4Spec := exactV4)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun args ab => ?_)
  dsimp only [exactV4, allocaRes, allocaResAux, cstringFromVecUnchecked_l2, wpFnTerm]
  rcases args with _ | ⟨v0, _ | _⟩
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · cases v0 with
    | int w0 x0 => cases w0 with
      | w64 =>
        dsimp only
        refine Entails.trans
          (by sep_perm : _ ⊢
            ⌜x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0#8 ∉ bs ∧
              bs.length + 1 ≤ maxReq ∧ ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + (bs.length + 1) < 2 ^ 63⌝ ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsToU64 (vecPtr + 8#64) .full ptr ∗
            ptsTo ptr .full bs ∗
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) 1 ∗
            block ptr (bs.length + 1) ∗
            (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, _, hno_nul, hmax, hptr_nz, hptr_al, hptr_63⟩ => ?_
        subst x0
        -- Block 0: load len, load cap, compare cap == len (false) -> Block 1
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env0a hEnv0a => ?_
        refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env0a _ _ (vecPtr + 16#64) .full
          (leBytes64 (BitVec.ofNat 64 bs.length))
          (by subst hEnv0a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
        have hdecLen : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 bs.length)) =
            .int .w64 (BitVec.ofNat 64 bs.length) := by simp [Val.decodeLE]
        rw [hdecLen]
        refine Entails.trans
          (by sep_perm : _ ⊢
            ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            (ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (vecPtr + 8#64) .full ptr ∗
              ptsTo ptr .full bs ∗
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) 1 ∗
              block ptr (bs.length + 1) ∗
              (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp))) ?_
        refine wpOps_cons_load_erased _ _ _ _ .w64 3 _ _ _ _ vecPtr .full
          (leBytes64 (BitVec.ofNat 64 (bs.length + 1)))
          (by subst hEnv0a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
        have hdecCap : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 (bs.length + 1))) =
            .int .w64 (BitVec.ofNat 64 (bs.length + 1)) := by simp [Val.decodeLE]
        rw [hdecCap]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0b hEnv0b => ?_
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        have hneCapLen : (BitVec.ofNat 64 (bs.length + 1) == BitVec.ofNat 64 bs.length) = false := by
          refine beq_eq_false_iff_ne.mpr fun h => ?_
          have := congrArg BitVec.toNat h
          have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
          simp only [BitVec.toNat_ofNat, hp] at this; omega
        subst hEnv0b; subst hEnv0a
        simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
          Val.asBool, ↓reduceDIte, hneCapLen, Bool.false_eq_true, ↓reduceIte]
        -- Block 1: load ptr, write 0#8 at ptr + len, compare cap <= len + 1 (true) -> Block 8
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1a hEnv1a => ?_
        refine Entails.trans
          (by sep_perm : _ ⊢
            ptsToU64 (vecPtr + 8#64) .full ptr ∗
            (ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsTo ptr .full bs ∗
              ptsToUninit (ptr + BitVec.ofNat 64 bs.length) 1 ∗
              block ptr (bs.length + 1) ∗
              (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp))) ?_
        refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env1a _ _ (vecPtr + 8#64) .full
          (leBytes64 ptr)
          (by subst hEnv1a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
        have hdecPtr : Val.decodeLE .w64 (leBytes64 ptr) = .int .w64 ptr := by simp [Val.decodeLE]
        rw [hdecPtr]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1b hEnv1b => ?_
        refine Entails.trans
          (by sep_perm : _ ⊢
            ptsToUninit (ptr + BitVec.ofNat 64 bs.length) 1 ∗
            (ptsToU64 (vecPtr + 8#64) .full ptr ∗
              ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsTo ptr .full bs ∗
              block ptr (bs.length + 1) ∗
              (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp))) ?_
        refine wpOps_cons_store_uninit_erased _ _ _ _ .w8 1 0 _ env1b _ _
          (ptr + BitVec.ofNat 64 bs.length)
          (by subst hEnv1b; subst hEnv1a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt,
            Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
        have hval0 : Val.encodeLE .w8 (envGet env1b 0) = [0#8] := by
          subst hEnv1b; subst hEnv1a; rfl
        rw [hval0]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1c hEnv1c => ?_
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        subst hEnv1c; subst hEnv1b; subst hEnv1a
        have hadd1 : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) :=
          bv64_ofNat_add_one (by omega)
        have hule : (BitVec.ofNat 64 (bs.length + 1)).ule (BitVec.ofNat 64 (bs.length + 1)) = true := by
          simp [BitVec.ule]
        simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
          Val.asBool, ↓reduceDIte, hadd1, hule, ↓reduceIte]
        -- Block 8: return [ptr, bs.length + 1]
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env8 hEnv8 => ?_
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        have hRet : envGetList env8 [2, 0] =
            [.int .w64 ptr, .int .w64 (BitVec.ofNat 64 (bs.length + 1))] := by
          subst hEnv8
          simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet,
            List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
        rw [hRet]
        refine Entails.trans ?_ (bupd_intro _)
        unfold RustCStringAt
        rw [ptsTo_append_nul (by omega)]
        refine Entails.trans
          (by sep_perm : _ ⊢
            (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗
            (ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
              ptsToU64 (vecPtr + 8#64) .full ptr ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ((ptsTo ptr .full bs ∗ ptsTo (ptr + BitVec.ofNat 64 bs.length) .full [0#8]) ∗
                block ptr (bs.length + 1)))) ?_
        refine sepConj_mono_right _ (pure_sepConj_intro_left ⟨rfl, rfl⟩ ?_)
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        exact pure_sepConj_intro_left ⟨hno_nul, hmax, hptr_nz, hptr_al, hptr_63⟩ Entails.rfl
      | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

/-- Pool-polymorphic growth contract (`cap = bs.length`) for `CString::__from_vec_unchecked`:
    handles both `bs = []` (fresh allocation of 1 byte) and `1 ≤ bs.length` (reallocation growth
    from `bs.length` to `bs.length + 1`) via `alloc_cstring:0` `finish_growB7`, updates
    `[vecPtr + 8]` with the new pointer, appends the trailing NUL byte, and returns
    `(newPtr, bs.length + 1)` in `(x0, x1)`. -/
@[expose] def cstringFromVecGrowSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (vecPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 112 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = vecPtr ∧
      0#8 ∉ bs ∧
      bs.length + 1 ≤ maxReq ∧
      bs.length + 1 ≤ 2 ^ 62 ∧
      ops.CanGrow b 1 1 bs.length (bs.length + 1)⌝ ∗
    RustVecU8AtPtr ops.Block vecPtr bs.length oldPtr bs maxReq ∗
    ops.Heap b
  post := fun _ rb' =>
    let newPtr := rb'.x0
    ⌜rb'.x1 = BitVec.ofNat 64 (bs.length + 1)⌝ ∗
    ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
    ptsToU64 (vecPtr + 8#64) .full newPtr ∗
    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
    RustCStringAt ops.Block newPtr bs maxReq ∗
    ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1))

#derive_abi_frames cstringFromVecGrowSpec

/-- ProofLib V4 verification of `CString::__from_vec_unchecked` on the growth path (`cap = len`,
    covering both `len = 0` fresh and `len ≥ 1` realloc via `alloc_cstring:0` `finish_growB7`). -/
theorem cstring_from_vec_grow_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl)
    (vecPtr oldPtr : BitVec 64) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19_from_vec_uncheckedAtom pl)
    (hcode_fg : ctx ⊢ CodeAtomLoaded
      alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom pl)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hven_fg : pl.veneerAt
      rNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19_from_vec_uncheckedAtom.id 0xb0 = none)
    (hven_fg_atom : ∀ off,
      pl.veneerAt alloc_cstring_rNvMs5_NtCshlmZ2E5RoO1_5alloc7raw_vecNtB5_11RawVecInner11finish_growB7Atom.id off = none) :
    AbiCallOk onExit
      (pl.atomAddr rNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19_from_vec_uncheckedAtom.id)
      ctx (cstringFromVecGrowSpec ops vecPtr oldPtr bs b maxReq) := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
    VerifiedLibraries.RustStd.FfiV4 in
  let fgStackNeed := 32 + Nat.max ops.allocStackNeed ops.reallocStackNeed
  let fgSpec (outPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 4 1
      pre := fun args =>
        match args with
        | [.int .w64 x0, .int .w64 x1, .int .w64 x2, .int .w64 x3] =>
          ⌜x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
            x1 = BitVec.ofNat 64 bs.length ∧ x2 = oldPtr ∧
            x3 = BitVec.ofNat 64 (bs.length + 1) ∧
            bs.length + 1 ≤ 2 ^ 62 ∧
            ops.CanGrow b 1 1 bs.length (bs.length + 1)⌝ ∗
          ptsToUninit outPtr 24 ∗
          RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗
          ops.Heap b
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [r0] =>
          match r0 with
          | .int .w64 newPtr =>
            ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
              newPtr.toNat + (bs.length + 1) ≤ USER_VA_LIMIT ∧
              newPtr.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
            ptsToU64 outPtr .full 0#64 ∗
            ptsToU64 (outPtr + 8#64) .full newPtr ∗
            ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsTo newPtr .full bs ∗
            ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗
            ops.Block newPtr (bs.length + 1) ∗
            ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1))
          | _ => ⌜False⌝
        | _ => ⌜False⌝ }
  have hFgAbi : ∀ outPtr : BitVec 64,
      ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr allocCstringFinishGrowB7Atom.id)
        (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 4 1 fgStackNeed .sysv) (fgSpec outPtr)) := by
    intro outPtr
    let fgAbi : AbiSpec :=
      { stackNeed := fgStackNeed
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
            rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = oldPtr ∧
            rb.x3 = BitVec.ofNat 64 (bs.length + 1) ∧
            bs.length + 1 ≤ 2 ^ 62 ∧
            ops.CanGrow b 1 1 bs.length (bs.length + 1)⌝ ∗
          ptsToUninit outPtr 24 ∗
          RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗
          ops.Heap b
        post := fun _ rb' =>
          let newPtr := rb'.x0
          ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
            newPtr.toNat + (bs.length + 1) ≤ USER_VA_LIMIT ∧
            newPtr.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
          ptsToU64 outPtr .full 0#64 ∗
          ptsToU64 (outPtr + 8#64) .full newPtr ∗
          ptsToU64 (outPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsTo newPtr .full bs ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗
          ops.Block newPtr (bs.length + 1) ∗
          ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1)) }
    refine fnSpecAt_of_abiCallOk_v4 (cc := cc4_1) (stackNeed := fgStackNeed)
      (abiSpec := fgAbi) (callConvToCallSig?_cc4_1 fgStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
    refine AbiCallOk.of_exact_stack fun rb hsp => ?_
    dsimp only [fgAbi]
    refine Reaches.mono_pre
      (by sep_perm : _ ⊢
        ⌜rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧
          rb.x1 = BitVec.ofNat 64 bs.length ∧ rb.x2 = oldPtr ∧
          rb.x3 = BitVec.ofNat 64 (bs.length + 1) ∧
          bs.length + 1 ≤ 2 ^ 62 ∧
          ops.CanGrow b 1 1 bs.length (bs.length + 1)⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp fgStackNeed ∗
          ptsToUninit outPtr 24 ∗
          RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗
          ops.Heap b)) ?_
    refine Reaches.pure_left fun ⟨hx0, hout, hx1, hx2, hx3, h62, hcan⟩ => ?_
    have hx3Nat : rb.x3.toNat = bs.length + 1 := by
      rw [hx3]; apply Nat.mod_eq_of_lt; omega
    by_cases hpos : 0 < bs.length
    · -- Realloc growth (`1 ≤ bs.length`)
      have hx1Nat : rb.x1.toNat = bs.length := by
        rw [hx1]; apply Nat.mod_eq_of_lt; omega
      have hx1Nz : rb.x1 ≠ 0#64 := by
        intro h0; have := congrArg BitVec.toNat h0
        rw [hx1Nat, show (0#64 : BitVec 64).toNat = 0 from rfl] at this; omega
      simp only [RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow, hpos, ↓reduceIte,
        Nat.one_mul] at hcan ⊢
      rw [RustVecBufOwn.pos_eq hpos]
      simp only [Nat.one_mul, Nat.sub_self, ptsToUninit_zero]
      refine Reaches.mono_pre
        (by sep_perm : _ ⊢
          ⌜bs.length ≤ bs.length ∧ bs.length ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < bs.length → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + bs.length ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + bs.length ≤ 2 ^ 64)⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp fgStackNeed ∗
            ptsToUninit outPtr 24 ∗ ptsTo oldPtr .full bs ∗ ops.Block oldPtr bs.length ∗
            ops.Heap b)) ?_
      refine Reaches.pure_left fun ⟨_, _, hold_nz, _, _⟩ => ?_
      have hcall := alloc_cstring_finish_grow_realloc_pool_atom_ok (ops.Heap b)
        (fun oldReq newReq => ops.Heap (ops.afterRealloc b oldReq newReq))
        ops.Block (ops.CanRealloc b) outPtr oldPtr bs ops.reallocStackNeed
        hcode_fg hven_fg_atom
        (fun oldReq => AbiCallOk.mono_ctx hops_ctx (ops.rust_realloc_ok oldPtr bs oldReq b))
        rb fgStackNeed hsp (Nat.add_le_add_left (Nat.le_max_right _ _) 32)
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
      · dsimp only [allocFinishGrowReallocPoolSpec]
        have hp : rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 ≠ 0#64 ∧
            rb.x2 = oldPtr ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ rb.x1.toNat ∧ 1 ≤ rb.x1.toNat ∧
            rb.x1.toNat ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧
            ops.CanRealloc b rb.x1.toNat rb.x3.toNat 1 := by
          rw [hx1Nat, hx3Nat]
          exact ⟨hx0, hout, hx1Nz, hx2, hold_nz, Nat.le_refl _, hpos, Nat.le_succ _, h62, hcan⟩
        rw [hx1Nat] at hp
        rw [hx1Nat, Nat.sub_self, ptsToUninit_zero]
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hp Entails.rfl))))
        sep_perm
      · intro _
        dsimp only [allocFinishGrowReallocPoolSpec]
        refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        rw [hx1Nat, hx3Nat, show bs.length + 1 - bs.length = 1 by omega]
        exact Entails.rfl
    · -- Fresh allocation (`bs.length = 0`, `bs = []`)
      obtain rfl : bs = [] := by
        cases bs with
        | nil => rfl
        | cons _ _ => simp at hpos
      simp only [List.length_nil, Nat.zero_add, RawVecPoolOps.CanGrow, RawVecPoolOps.afterGrow,
        Nat.lt_irrefl, ↓reduceIte, Nat.one_mul] at hcan hx1 hx3 hx3Nat ⊢
      rw [RustVecBufOwn.zero_eq]
      refine Reaches.mono_pre
        (by sep_perm : _ ⊢
          ⌜0 ≤ 0 ∧ 0 ≤ maxReq ∧ oldPtr ≠ 0#64 ∧ oldPtr.toNat < 2 ^ 63 ∧
            (0 < 0 → oldPtr.toNat % 16 = 0 ∧ oldPtr.toNat + 0 ≤ USER_VA_LIMIT ∧
              oldPtr.toNat + 0 ≤ 2 ^ 64)⌝ ∗
          ⌜([] : List (BitVec 8)) = []⌝ ∗
          (ctx ∗ regsOwn rb ∗ StackBelow rb.sp fgStackNeed ∗ ptsToUninit outPtr 24 ∗ ops.Heap b)) ?_
      refine Reaches.pure_left fun _ => Reaches.pure_left fun _ => ?_
      have hcall := alloc_cstring_finish_grow_fresh_pool_atom_ok (ops.Heap b)
        (fun newReq => ops.Heap (ops.afterAlloc b newReq))
        ops.Block (ops.CanAlloc b) outPtr ops.allocStackNeed
        hcode_fg hven_fg_atom
        (AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok)
        (AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b))
        rb fgStackNeed hsp (Nat.add_le_add_left (Nat.le_max_left _ _) 32)
      refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hcall)
      · dsimp only [allocFinishGrowFreshPoolSpec]
        have hp : rb.x0 = outPtr ∧ outPtr.toNat + 24 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
            1 ≤ rb.x3.toNat ∧ rb.x3.toNat ≤ 2 ^ 62 ∧ ops.CanAlloc b rb.x3.toNat 1 := by
          rw [hx3Nat]
          exact ⟨hx0, hout, hx1, Nat.le_refl _, h62, hcan⟩
        refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left hp Entails.rfl))))
        sep_perm
      · intro _
        dsimp only [allocFinishGrowFreshPoolSpec]
        refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        rw [hx3Nat]
        simp only [ptsTo_nil, BitVec.add_zero, emp_sepConj]
        exact Entails.rfl
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        sym = 1 ∧ ccId = ccId_gpr 4 1 ∧ ∃ outPtr, spec = fgSpec outPtr
      callsInd := fun _ _ _ => False }
  have hLower := cstringFromVecUnchecked_lower_grow_l2 (envCtx := envCtx) fgStackNeed
    hcode hven_fg
    (fun _ ⟨h0, _, _⟩ => by cases h0)
    (fun _ ⟨_, _, outPtr, hEq⟩ => hEq ▸ hFgAbi outPtr)
  let growV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 2
      pre := fun args =>
        match args with
        | [v0] =>
          match v0 with
          | .int .w64 x0 =>
            ⌜x0 = vecPtr ∧ 0#8 ∉ bs ∧ bs.length + 1 ≤ maxReq ∧ bs.length + 1 ≤ 2 ^ 62 ∧
              ops.CanGrow b 1 1 bs.length (bs.length + 1)⌝ ∗
            RustVecU8AtPtr ops.Block vecPtr bs.length oldPtr bs maxReq ∗
            ops.Heap b
          | _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [.int .w64 newPtr, .int .w64 r1] =>
          ⌜r1 = BitVec.ofNat 64 (bs.length + 1)⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (vecPtr + 8#64) .full newPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          RustCStringAt ops.Block newPtr bs maxReq ∗
          ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1))
        | _ => ⌜False⌝ }
  have hStackEq : 80 + fgStackNeed ≤ (cstringFromVecGrowSpec ops vecPtr oldPtr bs b maxReq).stackNeed := by
    dsimp only [cstringFromVecGrowSpec, fgStackNeed]; omega
  refine abiCallOk_of_v4_noTpidr (v4Spec := growV4)
    hStackEq (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun args ab => ?_)
  dsimp only [growV4, allocaRes, allocaResAux, cstringFromVecUnchecked_l2, wpFnTerm]
  rcases args with _ | ⟨v0, _ | _⟩
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · cases v0 with
    | int w0 x0 => cases w0 with
      | w64 =>
        dsimp only
        unfold RustVecU8AtPtr RustVecAtPtr
        simp only [Nat.one_mul]
        refine Entails.trans
          (by sep_perm : _ ⊢
            ⌜x0 = vecPtr ∧ 0#8 ∉ bs ∧ bs.length + 1 ≤ maxReq ∧ bs.length + 1 ≤ 2 ^ 62 ∧
              ops.CanGrow b 1 1 bs.length (bs.length + 1)⌝ ∗
            ⌜vecPtr ≠ 0#64 ∧ vecPtr.toNat % 8 = 0 ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ True⌝ ∗
            ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
            ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
            ptsToUninit (ab 0) 24 ∗
            RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗
            ops.Heap b ∗ emp) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hno_nul, hmax, h62, hcan⟩ => ?_
        refine pure_sepConj_elim_left fun _ => ?_
        refine pure_sepConj_elim_left fun hab0_bnd => ?_
        subst x0
        refine Entails.trans (by sep_perm : _ ⊢
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          ptsToUninit (ab 0) 24 ∗
          RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗
          ops.Heap b) ?_
        -- Block 0: load len, load cap, cap == len is true -> Block 6
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env0a hEnv0a => ?_
        refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env0a _ _ (vecPtr + 16#64) .full
          (leBytes64 (BitVec.ofNat 64 bs.length))
          (by subst hEnv0a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
        have hdecLen : Val.decodeLE .w64 (leBytes64 (BitVec.ofNat 64 bs.length)) =
            .int .w64 (BitVec.ofNat 64 bs.length) := by simp [Val.decodeLE]
        rw [hdecLen]
        refine Entails.trans
          (by sep_perm : _ ⊢
            ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
            (ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
              ptsToUninit (ab 0) 24 ∗
              RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗
              ops.Heap b)) ?_
        refine wpOps_cons_load_erased _ _ _ _ .w64 3 _ _ _ _ vecPtr .full
          (leBytes64 (BitVec.ofNat 64 bs.length))
          (by subst hEnv0a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
        rw [hdecLen]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0b hEnv0b => ?_
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        subst hEnv0b; subst hEnv0a
        simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
          envGetList, envGet, List.reverse, List.reverseAux, List.getD,
          List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
          Val.asBool, ↓reduceDIte, beq_self_eq_true, ↓reduceIte]
        -- Block 6: load oldPtr, call alloc_cstring:0 finish_growB7, load tag (= 0 != 1) -> Block 7
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env6a hEnv6a => ?_
        refine Entails.trans
          (by sep_perm : _ ⊢
            ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
            (ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              ptsToUninit (ab 0) 24 ∗
              RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗
              ops.Heap b)) ?_
        refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env6a _ _ (vecPtr + 8#64) .full
          (leBytes64 oldPtr)
          (by subst hEnv6a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
            List.reverse, List.reverseAux, List.getD, Val.as64]) (by simp [leBytes64]) ?_
        have hdecOld : Val.decodeLE .w64 (leBytes64 oldPtr) = .int .w64 oldPtr := by
          simp [Val.decodeLE]
        rw [hdecOld]
        refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env6b hEnv6b => ?_
        have hadd1 : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) :=
          bv64_ofNat_add_one (by omega)
        have hFgArgs : envGetList env6b [6, 2, 9, 4] =
            [.int .w64 (ab 0), .int .w64 (BitVec.ofNat 64 bs.length),
             .int .w64 oldPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 1))] := by
          subst hEnv6b; subst hEnv6a
          simp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet,
            List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
            List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte, BitVec.zero_or]
          have h0 : BitVec.ofInt 64 0 = 0#64 := rfl
          rw [h0, BitVec.add_zero, hadd1]
        refine Entails.trans
          (Q := (fgSpec (ab 0)).pre (envGetList env6b [6, 2, 9, 4]) ∗
            (ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
              ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
              ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length))) ?_ ?_
        · rw [hFgArgs]; dsimp only [fgSpec]
          refine Entails.trans
            (by sep_perm : _ ⊢
              (ptsToUninit (ab 0) 24 ∗ RustVecBufOwn ops.Block 1 bs.length oldPtr bs maxReq ∗ ops.Heap b) ∗
              (ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length))) ?_
          exact sepConj_mono_left _
            (pure_sepConj_intro_left ⟨rfl, hab0_bnd, rfl, rfl, rfl, h62, hcan⟩ Entails.rfl)
        · refine wpOps_cons_call_erased _ _ _ _ 1 (ccId_gpr 4 1) [6, 2, 9, 4] _ env6b _
            (fgSpec (ab 0)) _ ⟨rfl, rfl, ab 0, rfl⟩ fun fgRets => ?_
          rw [hFgArgs]
          rcases fgRets with _ | ⟨fr0, _ | _⟩
          · dsimp only [fgSpec]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
          · cases fr0 with
            | int frw newPtr => cases frw with
              | w64 =>
                dsimp only [fgSpec]
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
                      newPtr.toNat + (bs.length + 1) ≤ USER_VA_LIMIT ∧
                      newPtr.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
                    ptsToU64 (ab 0) .full 0#64 ∗
                    ptsToU64 (ab 0 + 8#64) .full newPtr ∗
                    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                    ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                    ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                    ptsTo newPtr .full bs ∗
                    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗
                    ops.Block newPtr (bs.length + 1) ∗
                    ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1))) ?_
                refine pure_sepConj_elim_left fun ⟨hnew_nz, hnew_al, hnew_va, _⟩ => ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env6c hEnv6c => ?_
                refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env6c _ _ (ab 0) .full
                  (leBytes64 0#64)
                  (by subst hEnv6c; simp [evalPureOps, evalCorePureOp, envGet, List.reverse,
                    List.reverseAux, List.getD, Val.as64])
                  (by simp [leBytes64]) ?_
                have hdec0 : Val.decodeLE .w64 (leBytes64 0#64) = .int .w64 0#64 := by
                  simp [Val.decodeLE]
                rw [hdec0]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env6d hEnv6d => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                subst hEnv6d; subst hEnv6c; subst hEnv6b; subst hEnv6a
                simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
                  envGetList, envGet, List.reverse, List.reverseAux, List.cons_append,
                  List.nil_append, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                  Option.getD_some, List.map, Val.asBool, ↓reduceDIte, BitVec.zero_or,
                  show (0#64 == 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte, hadd1]
                -- Block 7: load newPtr from [ab 0 + 8], store to [vecPtr + 8], reload, write NUL,
                -- compare (len+1) > (len+1) (false) -> Block 8
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env7a hEnv7a => ?_
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ptsToU64 (ab 0 + 8#64) .full newPtr ∗
                    (ptsToU64 (ab 0) .full 0#64 ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                      ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsTo newPtr .full bs ∗
                      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗
                      ops.Block newPtr (bs.length + 1) ∗
                      ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1)))) ?_
                refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env7a _ _ (ab 0 + 8#64) .full
                  (leBytes64 newPtr)
                  (by subst hEnv7a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse,
                    List.reverseAux, List.getD, Val.as64])
                  (by simp [leBytes64]) ?_
                have hdecNew : Val.decodeLE .w64 (leBytes64 newPtr) = .int .w64 newPtr := by
                  simp [Val.decodeLE]
                rw [hdecNew]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env7b hEnv7b => ?_
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
                    (ptsToU64 (ab 0 + 8#64) .full newPtr ∗
                      ptsToU64 (ab 0) .full 0#64 ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsTo newPtr .full bs ∗
                      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗
                      ops.Block newPtr (bs.length + 1) ∗
                      ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1)))) ?_
                refine wpOps_cons_store_full_erased _ _ _ _ .w64 0 2 _ env7b _ _ (vecPtr + 8#64)
                  (leBytes64 oldPtr)
                  (by subst hEnv7b; subst hEnv7a; simp [evalPureOps, evalCorePureOp, evalBinOp,
                    argAt, Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64])
                  (by simp [leBytes64]) ?_
                have hvalNew : Val.encodeLE .w64 (envGet env7b 2) = leBytes64 newPtr := by
                  subst hEnv7b; subst hEnv7a; rfl
                rw [hvalNew]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env7c hEnv7c => ?_
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ptsToU64 (vecPtr + 8#64) .full newPtr ∗
                    (ptsToU64 (ab 0 + 8#64) .full newPtr ∗
                      ptsToU64 (ab 0) .full 0#64 ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsTo newPtr .full bs ∗
                      ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗
                      ops.Block newPtr (bs.length + 1) ∗
                      ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1)))) ?_
                refine wpOps_cons_load_erased _ _ _ _ .w64 0 _ env7c _ _ (vecPtr + 8#64) .full
                  (leBytes64 newPtr)
                  (by subst hEnv7c; subst hEnv7b; subst hEnv7a; simp [evalPureOps, evalCorePureOp,
                    evalBinOp, argAt, Val.asInt, envGet, List.reverse, List.reverseAux,
                    List.getD, Val.as64]) (by simp [leBytes64]) ?_
                rw [hdecNew]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env7d hEnv7d => ?_
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) 1 ∗
                    (ptsToU64 (vecPtr + 8#64) .full newPtr ∗
                      ptsToU64 (ab 0 + 8#64) .full newPtr ∗
                      ptsToU64 (ab 0) .full 0#64 ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsTo newPtr .full bs ∗
                      ops.Block newPtr (bs.length + 1) ∗
                      ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1)))) ?_
                refine wpOps_cons_store_uninit_erased _ _ _ _ .w8 1 0 _ env7d _ _
                  (newPtr + BitVec.ofNat 64 bs.length)
                  (by subst hEnv7d; subst hEnv7c; subst hEnv7b; subst hEnv7a; simp [evalPureOps,
                    evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet, List.reverse,
                    List.reverseAux, List.getD, Val.as64]) ?_
                have hval0 : Val.encodeLE .w8 (envGet env7d 0) = [0#8] := by
                  subst hEnv7d; subst hEnv7c; subst hEnv7b; subst hEnv7a; rfl
                rw [hval0]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env7e hEnv7e => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                subst hEnv7e; subst hEnv7d; subst hEnv7c; subst hEnv7b; subst hEnv7a
                have hugt : (BitVec.ofNat 64 (bs.length + 1)).ult
                    (BitVec.ofNat 64 (bs.length + 1)) = false := by
                  simp [BitVec.ult]
                simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
                  envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
                  Val.asBool, ↓reduceDIte, hadd1, hugt, Bool.false_eq_true, ↓reduceIte]
                -- Block 8: return [newPtr, bs.length + 1] and reclaim ab 0
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env8 hEnv8 => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have hRet : envGetList env8 [2, 0] =
                    [.int .w64 newPtr, .int .w64 (BitVec.ofNat 64 (bs.length + 1))] := by
                  subst hEnv8
                  simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet,
                    List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
                rw [hRet]
                have hnew_63 : newPtr.toNat + (bs.length + 1) < 2 ^ 63 :=
                  Nat.lt_of_le_of_lt hnew_va (by decide)
                dsimp only
                unfold RustCStringAt
                rw [ptsTo_append_nul (by omega)]
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    (ptsToU64 (ab 0) .full 0#64 ∗
                      ptsToU64 (ab 0 + 8#64) .full newPtr ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 (bs.length + 1))) ∗
                    (ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
                      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ((ptsTo newPtr .full bs ∗
                        ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full [0#8]) ∗
                        ops.Block newPtr (bs.length + 1)) ∗
                      ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1)))) ?_
                refine Entails.trans (sepConj_mono_left _ (reclaim_24_cstr (ab 0) _ _ _)) ?_
                refine Entails.trans (bupd_frame_r _ _) ?_
                refine bupd_mono ?_
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    (ptsToUninit (ab 0) 24 ∗ emp) ∗
                    (ptsToU64 vecPtr .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (vecPtr + 8#64) .full newPtr ∗
                      ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ((ptsTo newPtr .full bs ∗
                        ptsTo (newPtr + BitVec.ofNat 64 bs.length) .full [0#8]) ∗
                        ops.Block newPtr (bs.length + 1)) ∗
                      ops.Heap (ops.afterGrow b 1 bs.length (bs.length + 1)))) ?_
                refine sepConj_mono (pure_sepConj_intro_left hab0_bnd Entails.rfl) ?_
                refine pure_sepConj_intro_left rfl ?_
                refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
                refine sepConj_mono_left _ ?_
                exact pure_sepConj_intro_left ⟨hno_nul, hmax, hnew_nz, hnew_al, hnew_63⟩ Entails.rfl
              | _ => dsimp only [fgSpec]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
            | _ => dsimp only [fgSpec]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
          · dsimp only [fgSpec]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

#derive_fn_specs sym "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked"
  from cstring_from_vec_exact_atom_ok as cstring_from_vec_exact_sym_ok

#derive_fn_specs sym "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked"
  from cstring_from_vec_grow_atom_ok as cstring_from_vec_grow_sym_ok

/-! ## 5. `CString::new::{<&str>, <&[u8]>}::spec_new_impl` (`304` B, `ccSret2`, `96` B frame) -/

/-- Pool-polymorphic 32-byte `Result<CString, NulError>` contract for
    `CString::new::{<&str>, <&[u8]>}::spec_new_impl`:
    allocates `bs.length + 1` bytes, copies `bs`, scans for interior NUL bytes (scalar loop for
    `1 ≤ bs.length ≤ 15`, `memchr_aligned` for `bs.length > 15`), and writes either `Ok(CString)`
    or `Err(NulError)` into `rb.x8` according to `Pure.findFirstByte bs 0#8`. -/
@[expose] def cstringSpecNewImplSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (allocStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 96 + Nat.max allocStackNeed 80
  pre := fun rb =>
    ⌜rb.x0 = srcPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length + 1 ≤ maxReq ∧
      bs.length + 1 ≤ 2 ^ 62 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      rb.x8.toNat + 32 ≤ 2 ^ 64 ∧
      canAlloc (bs.length + 1) 1⌝ ∗
    ptsTo srcPtr dq bs ∗
    ptsToUninit rb.x8 32 ∗
    heapIn
  post := fun rb _ =>
    ptsTo srcPtr dq bs ∗
    RustCStringResultAt block rb.x8 bs maxReq ∗
    heapOut (bs.length + 1)

#derive_abi_frames cstringSpecNewImplSpec

/-- NUL-free 24-byte `Ok(CString)` corollary for `CString::new::{<&str>, <&[u8]>}::spec_new_impl`:
    when `0#8 ∉ bs`, bytes `[rb.x8 + 24 .. rb.x8 + 32)` are never touched, so only 24 bytes of
    `sret` buffer are required. -/
@[expose] def cstringSpecNewImplNoNulSpec (heapIn : SepProp) (heapOut : Nat → SepProp)
    (block : BitVec 64 → Nat → SepProp) (canAlloc : Nat → Nat → Prop)
    (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (allocStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 96 + Nat.max allocStackNeed 80
  pre := fun rb =>
    ⌜0#8 ∉ bs ∧
      rb.x0 = srcPtr ∧
      rb.x1 = BitVec.ofNat 64 bs.length ∧
      bs.length + 1 ≤ maxReq ∧
      bs.length + 1 ≤ 2 ^ 62 ∧
      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      canAlloc (bs.length + 1) 1⌝ ∗
    ptsTo srcPtr dq bs ∗
    ptsToUninit rb.x8 24 ∗
    heapIn
  post := fun rb _ =>
    ptsTo srcPtr dq bs ∗
    RustCStringOkAt block rb.x8 bs maxReq ∗
    heapOut (bs.length + 1)

#derive_abi_frames cstringSpecNewImplNoNulSpec

private theorem ptsToUninit_split_32_24_8 (p : BitVec 64) :
    ptsToUninit p 32 = (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 8) :=
  ptsToUninit_add (addr := p) (m := 24) (n := 8) (by decide)

private theorem bv64_slt_zero_false_of_le_pow62 {n : Nat} (hn : n ≤ 2 ^ 62) :
    (BitVec.ofNat 64 n).slt 0#64 = false := by
  rw [BitVec.slt]
  have h1 : (BitVec.ofNat 64 n).toInt = (n : Int) := by
    rw [BitVec.toInt_eq_toNat_cond]
    have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
    simp only [BitVec.toNat_ofNat, hp, Nat.mod_eq_of_lt (show n < 18446744073709551616 by omega),
      show 2 * n < 18446744073709551616 by omega, ↓reduceIte]
  rw [h1]
  change decide ((n : Int) < 0) = false
  simp

private theorem zext8_32_eq_zero_iff (b : BitVec 8) :
    (BitVec.zeroExtend 32 b == 0#32) = (b == 0#8) := by
  cases h : (b == 0#8)
  · have hne : b ≠ 0#8 := beq_eq_false_iff_ne.mp h
    exact beq_eq_false_iff_ne.mpr fun heq => hne (by
      have := congrArg (BitVec.truncate 8) heq
      simpa [BitVec.truncate_eq_setWidth, BitVec.zeroExtend] using this)
  · rw [beq_iff_eq.mp h]; rfl

private theorem readSlice1_eq_getElem_cstr {bs : List (BitVec 8)} {i : Nat} (hi : i < bs.length) :
    AtomSep.Pure.readSlice bs i 1 = [bs[i]'hi] := by
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    have hj : j = 0 := by simp at h2; omega
    subst hj; simp

private theorem cstringSpecNew_blk10_wp
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    {block : BitVec 64 → Nat → SepProp} {heapOut : Nat → SepProp}
    {srcPtr sretPtr bufPtr tagBv nulIdxBv : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {maxReq : Nat}
    {fromVecV4 : BitVec 64 → BitVec 64 → ProofLib.V4.V4CallSpec SepProp}
    {sretPre : SepProp}
    (hFromVecCall : envCtx.calls 4 (ccId_gpr 1 2) (fromVecV4 (ab 0) bufPtr))
    (hFromVecPre : fromVecV4 (ab 0) bufPtr =
      { cc := ccId_gpr 1 2
        pre := fun args =>
          match args with
          | [.int .w64 x0] =>
            ⌜x0 = ab 0 ∧ (ab 0).toNat + 24 ≤ 2 ^ 64 ∧ 0#8 ∉ bs ∧
              bs.length + 1 ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
              bufPtr.toNat + (bs.length + 1) < 2 ^ 63⌝ ∗
            ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
            block bufPtr (bs.length + 1)
          | _ => ⌜False⌝
        post := fun _ rets =>
          match rets with
          | [r0, r1] =>
            match r0, r1 with
            | .int .w64 cstrPtr, .int .w64 cstrLen =>
              ⌜cstrPtr = bufPtr ∧ cstrLen = BitVec.ofNat 64 (bs.length + 1)⌝ ∗
              ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
              ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
              ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
              RustCStringAt block bufPtr bs maxReq
            | _, _ => ⌜False⌝
          | _ => ⌜False⌝ })
    (hab0 : (ab 0).toNat + 24 ≤ 2 ^ 64)
    (hmax : bs.length + 1 ≤ maxReq)
    (hbuf_nz : bufPtr ≠ 0#64) (hbuf_al : bufPtr.toNat % 16 = 0)
    (hbuf_63 : bufPtr.toNat + (bs.length + 1) < 2 ^ 63)
    (htag : match Pure.findFirstByte bs 0#8 with
      | none => tagBv = 0#64
      | some nulIdx => tagBv = 1#64 ∧ nulIdxBv = BitVec.ofNat 64 nulIdx)
    (hOkBranch : Pure.findFirstByte bs 0#8 = none →
      sretPre ⊢ ptsToUninit sretPtr 24 ∗
        ((ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗ heapOut (bs.length + 1) ∗
          (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) -∗ post []))
    (hErrBranch : ∀ nulIdx, Pure.findFirstByte bs 0#8 = some nulIdx →
      sretPre ⊢ ptsToUninit sretPtr 32 ∗
        ((ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 nulIdx) ∗
          ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1) ∗
          (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) -∗ post [])) :
    (ptsTo srcPtr dq bs ∗ sretPre ∗ ptsToUninit (ab 0) 24 ∗
      ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
      block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1)) ⊢
      ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
        FfiV4.cstringSpecNewStr_l2 ab (fun rets => |==> post rets) (fun rets => |==> tailPost rets)
        onExit 10
        [.int .w64 tagBv, .int .w64 nulIdxBv, .int .w64 sretPtr,
         .int .w64 (BitVec.ofNat 64 (bs.length + 1)), .int .w64 (BitVec.ofNat 64 bs.length),
         .int .w64 bufPtr] := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
    VerifiedLibraries.RustStd.FfiV4 in
  refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 10 _ _ rfl _ ?_
  refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env10 hEnv10 => ?_
  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
  cases hfind : Pure.findFirstByte bs 0#8 with
  | none =>
    rw [hfind] at htag
    subst tagBv
    subst hEnv10
    simp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet,
      List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, List.map, Val.asBool, ↓reduceDIte,
      show (0#64 != 1#64) = true from rfl, ↓reduceIte]
    -- Block 12: store Vec into ab 0, call __from_vec_unchecked, store Ok into [sret..sret+24)
    have hno_nul : 0#8 ∉ bs := (findFirstByte_eq_none_iff_not_mem bs 0#8).mp hfind
    let K : SepProp :=
      ((ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
        ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
        ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗ heapOut (bs.length + 1) ∗
        (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) -∗ post [])
    have hOk' : sretPre ⊢ ptsToUninit sretPtr 24 ∗ K := hOkBranch hfind
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hOk')) ?_
    rw [ptsToUninit_split_24_cstr (ab 0), ptsToUninit_split_24_cstr sretPtr]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 12 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env12a hEnv12a => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToUninit (ab 0) 8 ∗
        (ptsToUninit (ab 0 + 8#64) 8 ∗ ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
          ptsToUninit (sretPtr + 16#64) 8 ∗ K ∗
          ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ env12a _ _ (ab 0)
      (by subst hEnv12a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse,
        List.reverseAux, List.getD, Val.as64]) ?_
    have hv12a : Val.encodeLE .w64 (envGet env12a 4) = leBytes64 (BitVec.ofNat 64 (bs.length + 1)) := by
      subst hEnv12a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
        List.getD, Val.encodeLE]
    rw [hv12a]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env12b hEnv12b => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + 8#64) 8 ∗
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToUninit (ab 0 + 16#64) 8 ∗
          ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
          ptsToUninit (sretPtr + 16#64) 8 ∗ K ∗
          ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ env12b _ _ (ab 0 + 8#64)
      (by subst hEnv12b; subst hEnv12a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt,
        Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
    have hv12b : Val.encodeLE .w64 (envGet env12b 4) = leBytes64 bufPtr := by
      subst hEnv12b; subst hEnv12a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse,
        List.reverseAux, List.getD, Val.encodeLE]
    rw [hv12b]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env12c hEnv12c => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToUninit (ab 0 + 16#64) 8 ∗
        (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
          ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
          ptsToUninit (sretPtr + 16#64) 8 ∗ K ∗
          ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 6 _ env12c _ _ (ab 0 + 16#64)
      (by subst hEnv12c; subst hEnv12b; subst hEnv12a; simp [evalPureOps, evalCorePureOp, envGet,
        List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
    have hv12c : Val.encodeLE .w64 (envGet env12c 6) = leBytes64 (BitVec.ofNat 64 bs.length) := by
      subst hEnv12c; subst hEnv12b; subst hEnv12a; simp [evalPureOps, evalCorePureOp, envGet,
        List.reverse, List.reverseAux, List.getD, Val.encodeLE]
    rw [hv12c]
    have hCallArg : envGetList env12c [4] = [.int .w64 (ab 0)] := by
      subst hEnv12c; subst hEnv12b; subst hEnv12a
      simp [evalPureOps, evalCorePureOp, envGetList, envGet, List.reverse, List.reverseAux,
        List.getD]
    refine Entails.trans
      (Q := (fromVecV4 (ab 0) bufPtr).pre (envGetList env12c [4]) ∗
        (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
          ptsToUninit (sretPtr + 16#64) 8 ∗ K ∗
          ptsTo srcPtr dq bs ∗ heapOut (bs.length + 1))) ?_ ?_
    · rw [hCallArg, hFromVecPre]; dsimp only
      refine Entails.trans
        (by sep_perm : _ ⊢
          (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
            ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo bufPtr .full bs ∗
            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
            block bufPtr (bs.length + 1)) ∗
          (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 8 ∗
            ptsToUninit (sretPtr + 16#64) 8 ∗ K ∗
            ptsTo srcPtr dq bs ∗ heapOut (bs.length + 1))) ?_
      exact sepConj_mono_left _
        (pure_sepConj_intro_left ⟨rfl, hab0, hno_nul, hmax, hbuf_nz, hbuf_al, hbuf_63⟩ Entails.rfl)
    · refine wpOps_cons_call_erased _ _ _ _ 4 (ccId_gpr 1 2) [4] _ env12c _
        (fromVecV4 (ab 0) bufPtr) _ hFromVecCall fun fvRets => ?_
      rw [hCallArg, hFromVecPre]
      rcases fvRets with _ | ⟨r0, _ | ⟨r1, _ | _⟩⟩
      · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      · cases r0 with
        | int w0 cstrPtr => cases w0 with
          | w64 =>
            cases r1 with
            | int w1 cstrLen => cases w1 with
              | w64 =>
                dsimp only
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ⌜cstrPtr = bufPtr ∧ cstrLen = BitVec.ofNat 64 (bs.length + 1)⌝ ∗
                    ptsToUninit (sretPtr + 8#64) 8 ∗
                    ptsToUninit (sretPtr + 16#64) 8 ∗
                    ptsToUninit sretPtr 8 ∗
                    ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                    ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                    ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                    K ∗ ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗
                    heapOut (bs.length + 1)) ?_
                refine pure_sepConj_elim_left fun ⟨hcptr, hclen⟩ => ?_
                subst cstrPtr; subst cstrLen
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env12d hEnv12d => ?_
                refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ env12d _ _ (sretPtr + 8#64)
                  (by subst hEnv12d; subst hEnv12c; subst hEnv12b; subst hEnv12a
                      simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
                        List.reverse, List.reverseAux, List.cons_append, List.nil_append,
                        List.getD, Val.as64]) ?_
                have hv12d : Val.encodeLE .w64 (envGet env12d 4) = leBytes64 bufPtr := by
                  subst hEnv12d; subst hEnv12c; subst hEnv12b; subst hEnv12a
                  simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
                    List.cons_append, List.nil_append, List.getD, Val.encodeLE]
                rw [hv12d]
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env12e hEnv12e => ?_
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ptsToUninit (sretPtr + 16#64) 8 ∗
                    (ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                      ptsToUninit sretPtr 8 ∗
                      ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      K ∗ ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗
                      heapOut (bs.length + 1))) ?_
                refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 5 _ env12e _ _ (sretPtr + 16#64)
                  (by subst hEnv12e; subst hEnv12d; subst hEnv12c; subst hEnv12b; subst hEnv12a
                      simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
                        List.reverse, List.reverseAux, List.cons_append, List.nil_append,
                        List.getD, Val.as64]) ?_
                have hv12e : Val.encodeLE .w64 (envGet env12e 5) =
                    leBytes64 (BitVec.ofNat 64 (bs.length + 1)) := by
                  subst hEnv12e; subst hEnv12d; subst hEnv12c; subst hEnv12b; subst hEnv12a
                  simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
                    List.cons_append, List.nil_append, List.getD, Val.encodeLE]
                rw [hv12e]
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ptsToUninit sretPtr 8 ∗
                    (ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                      K ∗ ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗
                      heapOut (bs.length + 1))) ?_
                refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 15 4 _ env12e _ _ sretPtr
                  (by subst hEnv12e; subst hEnv12d; subst hEnv12c; subst hEnv12b; subst hEnv12a
                      simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
                        List.cons_append, List.nil_append, List.getD, Val.as64]) ?_
                have hv12f : Val.encodeLE .w64 (envGet env12e 4) =
                    leBytes64 0xffffffffffffffff#64 := by
                  subst hEnv12e; subst hEnv12d; subst hEnv12c; subst hEnv12b; subst hEnv12a
                  simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
                    List.cons_append, List.nil_append, List.getD, Val.encodeLE]
                rw [hv12f]
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                have hpt0 : ptsTo sretPtr .full (leBytes64 0xffffffffffffffff#64) =
                    ptsToU64 sretPtr .full 0xffffffffffffffff#64 := rfl
                rw [hpt0]
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    (ptsToU64 (ab 0) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                      ptsToU64 (ab 0 + 8#64) .full bufPtr ∗
                      ptsToU64 (ab 0 + 16#64) .full (BitVec.ofNat 64 bs.length)) ∗
                    ((ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
                      ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1))) ∗
                     (ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗
                      heapOut (bs.length + 1)) ∗ K)) ?_
                refine Entails.trans (sepConj_mono_left _ (reclaim_24_cstr (ab 0) _ _ _)) ?_
                refine Entails.trans (bupd_frame_r _ _) ?_
                refine bupd_mono ?_
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    K ∗
                    (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
                     ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                     ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                     ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗
                     heapOut (bs.length + 1) ∗ (ptsToUninit (ab 0) 24 ∗ emp))) ?_
                refine Entails.trans
                  (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
                      (sepConj_mono_right _ (pure_sepConj_intro_left hab0 Entails.rfl)))))))) ?_
                exact sepImp_elim Entails.rfl
              | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
            | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
          | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
        | _ => dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
      · dsimp only; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
  | some nulIdx =>
    rw [hfind] at htag
    obtain ⟨rfl, rfl⟩ := htag
    subst hEnv10
    simp only [evalPureOps, evalCorePureOp, evalCmpPred, argAt, Val.asInt, envGetList, envGet,
      List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, List.map, Val.asBool, ↓reduceDIte,
      show (1#64 != 1#64) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    -- Block 11: store Err(NulError) = (len+1, bufPtr, len, nulIdx) into [sret..sret+32)
    let K : SepProp :=
      ((ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
        ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
        ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 nulIdx) ∗
        ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
        ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
        block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1) ∗
        (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp)) -∗ post [])
    have hErr' : sretPre ⊢ ptsToUninit sretPtr 32 ∗ K := hErrBranch nulIdx hfind
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hErr')) ?_
    rw [ptsToUninit_split_32_24_8 sretPtr, ptsToUninit_split_24_cstr sretPtr]
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 11 _ _ rfl _ ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToUninit sretPtr 8 ∗
        (ptsToUninit (sretPtr + 8#64) 8 ∗ ptsToUninit (sretPtr + 16#64) 8 ∗
          ptsToUninit (sretPtr + 24#64) 8 ∗ K ∗
          ptsTo srcPtr dq bs ∗ ptsToUninit (ab 0) 24 ∗
          ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 3 2 _ _ _ _ sretPtr
      (by simp [envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
    have hv11a : Val.encodeLE .w64
        (envGet ([Val.int .w64 (BitVec.ofNat 64 nulIdx), Val.int .w64 sretPtr,
          Val.int .w64 (BitVec.ofNat 64 (bs.length + 1)),
          Val.int .w64 (BitVec.ofNat 64 bs.length), Val.int .w64 bufPtr].reverse) 2) =
        leBytes64 (BitVec.ofNat 64 (bs.length + 1)) := by
      simp [envGet, List.reverse, List.reverseAux, List.getD, Val.encodeLE]
    rw [hv11a]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env11a hEnv11a => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToUninit (sretPtr + 8#64) 8 ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToUninit (sretPtr + 16#64) 8 ∗ ptsToUninit (sretPtr + 24#64) 8 ∗ K ∗
          ptsTo srcPtr dq bs ∗ ptsToUninit (ab 0) 24 ∗
          ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 2 _ env11a _ _ (sretPtr + 8#64)
      (by subst hEnv11a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
        List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
    have hv11b : Val.encodeLE .w64 (envGet env11a 2) = leBytes64 bufPtr := by
      subst hEnv11a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse, List.reverseAux,
        List.getD, Val.encodeLE]
    rw [hv11b]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env11b hEnv11b => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToUninit (sretPtr + 16#64) 8 ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToUninit (sretPtr + 24#64) 8 ∗ K ∗
          ptsTo srcPtr dq bs ∗ ptsToUninit (ab 0) 24 ∗
          ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 5 _ env11b _ _ (sretPtr + 16#64)
      (by subst hEnv11b; subst hEnv11a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt,
        Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
    have hv11c : Val.encodeLE .w64 (envGet env11b 5) = leBytes64 (BitVec.ofNat 64 bs.length) := by
      subst hEnv11b; subst hEnv11a; simp [evalPureOps, evalCorePureOp, envGet, List.reverse,
        List.reverseAux, List.getD, Val.encodeLE]
    rw [hv11c]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env11c hEnv11c => ?_
    refine Entails.trans
      (by sep_perm : _ ⊢
        ptsToUninit (sretPtr + 24#64) 8 ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ K ∗
          ptsTo srcPtr dq bs ∗ ptsToUninit (ab 0) 24 ∗
          ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
    refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 10 _ env11c _ _ (sretPtr + 24#64)
      (by subst hEnv11c; subst hEnv11b; subst hEnv11a; simp [evalPureOps, evalCorePureOp, evalBinOp,
        argAt, Val.asInt, envGet, List.reverse, List.reverseAux, List.getD, Val.as64]) ?_
    have hv11d : Val.encodeLE .w64 (envGet env11c 10) = leBytes64 (BitVec.ofNat 64 nulIdx) := by
      subst hEnv11c; subst hEnv11b; subst hEnv11a; simp [evalPureOps, evalCorePureOp, envGet,
        List.reverse, List.reverseAux, List.getD, Val.encodeLE]
    rw [hv11d]
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine Entails.trans ?_ (bupd_intro _)
    have hpt3 : ptsTo (sretPtr + 24#64) .full (leBytes64 (BitVec.ofNat 64 nulIdx)) =
        ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 nulIdx) := rfl
    rw [hpt3]
    refine Entails.trans
      (by sep_perm : _ ⊢
        K ∗
        (ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
         ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
         ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 nulIdx) ∗
         ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
         ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
         block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1) ∗
         (ptsToUninit (ab 0) 24 ∗ emp))) ?_
    refine Entails.trans
      (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _
            (pure_sepConj_intro_left hab0 Entails.rfl))))))))))) ?_
    exact sepImp_elim Entails.rfl

private theorem cstringSpecNew_blk5_loop_wp
    {envCtx : ProofLib.Arm64.V4.Arm64EnvCtx} {ab : ProofLib.V4.AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {post tailPost : List ProofLib.V4.Val → SepProp}
    {srcPtr sretPtr bufPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp}
    (hlen64 : bs.length < 2 ^ 64)
    (hBlk10 : ∀ tagBv nulIdxBv : BitVec 64,
      (match Pure.findFirstByte bs 0#8 with
       | none => tagBv = 0#64
       | some nulIdx => tagBv = 1#64 ∧ nulIdxBv = BitVec.ofNat 64 nulIdx) →
      (ptsTo srcPtr dq bs ∗ R) ⊢
        ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          FfiV4.cstringSpecNewStr_l2 ab post tailPost onExit 10
          [.int .w64 tagBv, .int .w64 nulIdxBv, .int .w64 sretPtr,
           .int .w64 (BitVec.ofNat 64 (bs.length + 1)), .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 bufPtr]) :
    ∀ (rem idx : Nat),
      idx + rem = bs.length →
      idx < bs.length →
      Pure.findFirstByte bs 0#8 = Pure.findFirstByteFrom bs 0#8 idx →
      (ptsTo srcPtr dq bs ∗ R) ⊢
        ProofLib.V4.wpBlockTerm ProofLib.Arm64.V4.arm64V4Arch .erased envCtx { tlsBase := 0#64 }
          FfiV4.cstringSpecNewStr_l2 ab post tailPost onExit 5
          [.int .w64 1#64, .int .w64 (BitVec.ofNat 64 idx), .int .w64 sretPtr,
           .int .w64 (BitVec.ofNat 64 (bs.length + 1)), .int .w64 (BitVec.ofNat 64 bs.length),
           .int .w64 bufPtr, .int .w64 srcPtr] := by
  open ProofLib.V4 ProofLib.Arm64.V4 VerifiedLibraries.RustStd.FfiV4 in
  intro rem
  induction rem with
  | zero => intro idx hsum hlt; omega
  | succ rem' ih =>
    intro idx hsum hlt hfind_eq
    refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 5 _ _ rfl _ ?_
    refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env5a hEnv5a => ?_
    refine wpOps_cons_load_ro_erased _ _ _ _ .w8 0 _ env5a _ _ srcPtr dq bs idx [bs[idx]'hlt]
      (by subst hEnv5a; simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGet,
        List.reverse, List.reverseAux, List.getD, Val.as64])
      (by simp [MemW.bytes]; omega)
      (readSlice1_eq_getElem_cstr hlt) ?_
    have hdecB : Val.decodeLE .w8 [bs[idx]'hlt] = .int .w8 (bs[idx]'hlt) := by
      simp [Val.decodeLE]
    rw [hdecB]
    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env5b hEnv5b => ?_
    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
    subst hEnv5b; subst hEnv5a
    simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList,
      envGet, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
      List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool, ↓reduceDIte,
      zext8_32_eq_zero_iff]
    by_cases hzero : bs[idx]'hlt = 0#8
    · simp only [hzero, beq_self_eq_true, ↓reduceIte]
      have hsome : Pure.findFirstByte bs 0#8 = some idx := by
        rw [hfind_eq, Pure.findFirstByteFrom_step_eq hlt hzero]
      exact hBlk10 1#64 (BitVec.ofNat 64 idx) (by rw [hsome]; exact ⟨rfl, rfl⟩)
    · have hne : (bs[idx]'hlt == 0#8) = false := beq_eq_false_iff_ne.mpr hzero
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hstep : Pure.findFirstByte bs 0#8 = Pure.findFirstByteFrom bs 0#8 (idx + 1) := by
        rw [hfind_eq, Pure.findFirstByteFrom_step_ne hlt hzero]
      -- Block 6: idx' = idx + 1, compare bs.length != idx'
      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 6 _ _ rfl _ ?_
      refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env6 hEnv6 => ?_
      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
      subst hEnv6
      have hadd1 : BitVec.ofNat 64 idx + 1#64 = BitVec.ofNat 64 (idx + 1) :=
        bv64_ofNat_add_one (by omega)
      simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt, envGetList,
        envGet, List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool, ↓reduceDIte, hadd1]
      by_cases hdone : idx + 1 = bs.length
      · have heq : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (idx + 1)) = false := by
          rw [hdone]; simp
        simp only [heq, Bool.false_eq_true, ↓reduceIte]
        -- Block 7 -> Block 10 with tag = 0#64
        refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 7 _ _ rfl _ ?_
        refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env7 hEnv7 => ?_
        refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
        subst hEnv7
        simp only [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList, envGet,
          List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.getD_some, List.map, ↓reduceDIte, BitVec.zero_or]
        have hnone : Pure.findFirstByte bs 0#8 = none := by
          rw [hstep, Pure.findFirstByteFrom_ge (by omega)]
        exact hBlk10 0#64 (BitVec.ofNat 64 bs.length) (by rw [hnone])
      · have hneLen : (BitVec.ofNat 64 bs.length != BitVec.ofNat 64 (idx + 1)) = true := by
          refine bne_iff_ne.mpr fun h => hdone ?_
          have := congrArg BitVec.toNat h
          have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
          simp only [BitVec.toNat_ofNat, hp,
            Nat.mod_eq_of_lt (show bs.length < 18446744073709551616 by omega),
            Nat.mod_eq_of_lt (show idx + 1 < 18446744073709551616 by omega)] at this
          omega
        simp only [hneLen, ↓reduceIte]
        exact ih (idx + 1) (by omega) (by omega) hstep

private theorem cstringSpecNew_wp_core
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allocStackNeed : Nat) (maxReq : Nat)
    (sretPreOf : BitVec 64 → SepProp)
    (postOf : BitVec 64 → SepProp)
    (hcode : ctx ⊢ CodeAtomLoaded FfiV4.cstringSpecNewStrAtom pl)
    (hven_shim : pl.veneerAt FfiV4.cstringSpecNewStrAtom.id 0x2c = none)
    (hven_alloc : pl.veneerAt FfiV4.cstringSpecNewStrAtom.id 0x3c = none)
    (hven_memcpy : pl.veneerAt FfiV4.cstringSpecNewStrAtom.id 0x58 = none)
    (hven_memchr : pl.veneerAt FfiV4.cstringSpecNewStrAtom.id 0xa4 = none)
    (hven_fromVec : pl.veneerAt FfiV4.cstringSpecNewStrAtom.id 0xdc = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmemchr : AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned")
      ctx (memchrAlignedSpec srcPtr dq bs))
    (hfromVec : ∀ vecPtr bufPtr : BitVec 64, AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked")
      ctx (cstringFromVecExactSpec block vecPtr bufPtr bs maxReq))
    (hOkBranch : ∀ sretPtr bufPtr : BitVec 64,
      Pure.findFirstByte bs 0#8 = none →
      sretPreOf sretPtr ⊢ ptsToUninit sretPtr 24 ∗
        ((ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗ heapOut (bs.length + 1)) -∗
         postOf sretPtr))
    (hErrBranch : ∀ (sretPtr bufPtr : BitVec 64) (nulIdx : Nat),
      Pure.findFirstByte bs 0#8 = some nulIdx →
      sretPreOf sretPtr ⊢ ptsToUninit sretPtr 32 ∗
        ((ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 nulIdx) ∗
          ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1)) -∗
         postOf sretPtr)) :
    AbiCallOk onExit (pl.atomAddr FfiV4.cstringSpecNewStrAtom.id) ctx
      { stackNeed := 96 + Nat.max allocStackNeed 80
        pre := fun rb =>
          ⌜rb.x0 = srcPtr ∧
            rb.x1 = BitVec.ofNat 64 bs.length ∧
            bs.length + 1 ≤ maxReq ∧
            bs.length + 1 ≤ 2 ^ 62 ∧
            srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
            canAlloc (bs.length + 1) 1⌝ ∗
          ptsTo srcPtr dq bs ∗
          sretPreOf rb.x8 ∗
          heapIn
        post := fun rb _ => postOf rb.x8 } := by
  open ProofLib.V4 ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
    VerifiedLibraries.RustStd.FfiV4 in
  let shimV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 0 0
      pre := fun args => match args with | [] => emp | _ => ⌜False⌝
      post := fun _ rets => match rets with | [] => emp | _ => ⌜False⌝ }
  let allocV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 2 1
      pre := fun args =>
        match args with
        | [v0, v1] =>
          match v0, v1 with
          | .int .w64 reqBv, .int .w64 alignBv =>
            ⌜1 ≤ reqBv.toNat ∧ reqBv.toNat ≤ 2 ^ 62 ∧ alignBv.toNat ≤ 16 ∧
              alignBv.toNat ≤ reqBv.toNat ∧ canAlloc reqBv.toNat alignBv.toNat⌝ ∗ heapIn
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 reqBv, .int .w64 _], .int .w64 ptr =>
            ⌜ptr ≠ 0#64 ∧ ptr.toNat % 16 = 0 ∧
              ptr.toNat + reqBv.toNat ≤ USER_VA_LIMIT ∧ ptr.toNat + reqBv.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit ptr reqBv.toNat ∗ block ptr reqBv.toNat ∗ heapOut reqBv.toNat
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let memcpyV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        match args with
        | [v0, v1, v2] =>
          match v0, v1, v2 with
          | .int .w64 dst, .int .w64 src, .int .w64 n =>
            ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
            ptsToUninit dst n.toNat ∗ ptsTo src dq bs
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0] =>
          match args, r0 with
          | [.int .w64 dst, .int .w64 src, .int .w64 _], .int .w64 ret0 =>
            ptsTo dst .full bs ∗ ptsTo src dq bs ∗ ⌜ret0 = dst⌝
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let memchrV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 2
      pre := fun args =>
        match args with
        | [v0, v1, v2] =>
          match v0, v1, v2 with
          | .int .w64 _, .int .w64 p, .int .w64 n =>
            ⌜p = srcPtr ∧ n = BitVec.ofNat 64 bs.length ∧
              16 ≤ bs.length ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 64⌝ ∗
            ptsTo srcPtr dq bs
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match rets with
        | [r0, r1] =>
          match args, r0, r1 with
          | [.int .w64 needle, .int .w64 _, .int .w64 _], .int .w64 x0, .int .w64 x1 =>
            ⌜Option.casesOn (Pure.findFirstByte bs (needle.truncate 8))
              (x0 = 0#64) (fun idx => x0 = 1#64 ∧ x1 = BitVec.ofNat 64 idx)⌝ ∗
            ptsTo srcPtr dq bs
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let fromVecV4 (vecPtr bufPtr : BitVec 64) : V4CallSpec SepProp :=
    { cc := ccId_gpr 1 2
      pre := fun args =>
        match args with
        | [.int .w64 x0] =>
          ⌜x0 = vecPtr ∧ vecPtr.toNat + 24 ≤ 2 ^ 64 ∧ 0#8 ∉ bs ∧
            bs.length + 1 ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
            bufPtr.toNat + (bs.length + 1) < 2 ^ 63⌝ ∗
          ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
          ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
          ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
          ptsTo bufPtr .full bs ∗
          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
          block bufPtr (bs.length + 1)
        | _ => ⌜False⌝
      post := fun _ rets =>
        match rets with
        | [r0, r1] =>
          match r0, r1 with
          | .int .w64 cstrPtr, .int .w64 cstrLen =>
            ⌜cstrPtr = bufPtr ∧ cstrLen = BitVec.ofNat 64 (bs.length + 1)⌝ ∗
            ptsToU64 vecPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
            ptsToU64 (vecPtr + 8#64) .full bufPtr ∗
            ptsToU64 (vecPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
            RustCStringAt block bufPtr bs maxReq
          | _, _ => ⌜False⌝
        | _ => ⌜False⌝ }
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym ccId spec =>
        (sym = 0 ∧ ccId = ccId_gpr 0 0 ∧ spec = shimV4) ∨
        (sym = 1 ∧ ccId = ccId_gpr 2 1 ∧ spec = allocV4) ∨
        (sym = 2 ∧ ccId = ccId_gpr 3 1 ∧ spec = memcpyV4) ∨
        (sym = 3 ∧ ccId = ccId_gpr 3 2 ∧ spec = memchrV4) ∨
        (sym = 4 ∧ ccId = ccId_gpr 1 2 ∧ ∃ vecPtr bufPtr, spec = fromVecV4 vecPtr bufPtr)
      callsInd := fun _ _ _ => False }
  have hShimFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 0 0 0 .sysv) shimV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc0_0) (stackNeed := 0)
      (callConvToCallSig?_cc0_0 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hshim
  have hAllocFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 2 1 allocStackNeed .sysv) allocV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := allocStackNeed)
      (callConvToCallSig?_cc2_1 allocStackNeed .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) halloc
  have hMemcpyFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "memcpy")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 1 0 .sysv) memcpyV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0)
      (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemcpy
  have hMemchrFn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 3 2 0 .sysv) memchrV4) :=
    fnSpecAt_of_abiCallOk_v4 (cc := cc3_2) (stackNeed := 0)
      (callConvToCallSig?_cc3_2 0 .sysv) (Nat.le_refl _)
      (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hmemchr
  have hFromVecFn : ∀ vecPtr bufPtr, ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit
      (pl.symAddr "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked")
      (V4CallSpec.toCallSpec (AtomSep.ABI.V2.CallSig.c 1 2 80 .sysv) (fromVecV4 vecPtr bufPtr)) :=
    fun vecPtr bufPtr =>
      fnSpecAt_of_abiCallOk_v4 (cc := cc1_2) (stackNeed := 80)
        (callConvToCallSig?_cc1_2 80 .sysv) (Nat.le_refl _)
        (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) (hfromVec vecPtr bufPtr)
  have hLower := cstringSpecNewStr_lower_l2 (envCtx := envCtx) allocStackNeed 80
    hcode hven_shim hven_alloc hven_memcpy hven_memchr hven_fromVec
    (fun _ h => by rcases h with ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩; exact hShimFn; all_goals cases h0)
    (fun _ h => by rcases h with ⟨h0, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩; cases h0; exact hAllocFn; all_goals cases h0)
    (fun _ h => by rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩; cases h0; cases h0; exact hMemcpyFn; all_goals cases h0)
    (fun _ h => by rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, rfl⟩ | ⟨h0, _, _⟩; cases h0; cases h0; cases h0; exact hMemchrFn; cases h0)
    (fun _ h => by
      rcases h with ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, vp, bp, rfl⟩
      · cases h0
      · cases h0
      · cases h0
      · cases h0
      · exact hFromVecFn vp bp)
  let newV4 : V4CallSpec SepProp :=
    { cc := ccId_sret 2
      pre := fun args =>
        match args with
        | [v0, v1, v2] =>
          match v0, v1, v2 with
          | .int .w64 x0, .int .w64 x1, .int .w64 x8 =>
            ⌜x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
              bs.length + 1 ≤ maxReq ∧ bs.length + 1 ≤ 2 ^ 62 ∧
              srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ canAlloc (bs.length + 1) 1⌝ ∗
            ptsTo srcPtr dq bs ∗ sretPreOf x8 ∗ heapIn
          | _, _, _ => ⌜False⌝
        | _ => ⌜False⌝
      post := fun args rets =>
        match args, rets with
        | [.int .w64 _, .int .w64 _, .int .w64 x8], [] => postOf x8
        | _, _ => ⌜False⌝ }
  refine abiCallOk_of_v4_noTpidr (v4Spec := newV4)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) hLower (fun args ab => ?_)
  dsimp only [newV4, allocaRes, allocaResAux, cstringSpecNewStr_l2, wpFnTerm]
  rcases args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · cases v0 with
    | int w0 x0 => cases w0 with
      | w64 =>
        cases v1 with
        | int w1 x1 => cases w1 with
          | w64 =>
            cases v2 with
            | int w2 sretPtr => cases w2 with
              | w64 =>
                dsimp only
                refine Entails.trans
                  (by sep_perm : _ ⊢
                    ⌜x0 = srcPtr ∧ x1 = BitVec.ofNat 64 bs.length ∧
                      bs.length + 1 ≤ maxReq ∧ bs.length + 1 ≤ 2 ^ 62 ∧
                      srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ canAlloc (bs.length + 1) 1⌝ ∗
                    ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
                    ptsTo srcPtr dq bs ∗ sretPreOf sretPtr ∗ heapIn ∗ ptsToUninit (ab 0) 24) ?_
                refine pure_sepConj_elim_left fun ⟨hx0, hx1, hmax, h62, hsrc_bnd, hcan⟩ => ?_
                refine pure_sepConj_elim_left fun hab0_bnd => ?_
                subst x0; subst hx1
                have hadd1 : BitVec.ofNat 64 bs.length + 1#64 = BitVec.ofNat 64 (bs.length + 1) :=
                  bv64_ofNat_add_one (by omega)
                -- Block 0: adds x20, x1, #1; b.mi 13 else 1
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 0 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env0 hEnv0 => ?_
                refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                subst hEnv0
                have hslt : (BitVec.ofNat 64 (bs.length + 1)).slt 0#64 = false :=
                  bv64_slt_zero_false_of_le_pow62 h62
                simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt, Val.asInt,
                  envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                  List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, List.map,
                  Val.asBool, ↓reduceDIte, hadd1, hslt, Bool.false_eq_true, ↓reduceIte]
                -- Block 1: call shim, call ___rust_alloc(bs.length + 1, 1), check != 0 -> Block 2
                refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 1 _ _ rfl _ ?_
                refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1a hEnv1a => ?_
                refine Entails.trans (Entails.of_eq (emp_sepConj _).symm) ?_
                refine wpOps_cons_call_erased _ _ _ _ 0 (ccId_gpr 0 0) [] _ env1a _ shimV4 _
                  (Or.inl ⟨rfl, rfl, rfl⟩) fun shimRets => ?_
                rcases shimRets with _ | _
                · dsimp only [shimV4]
                  refine Entails.trans (Entails.of_eq (sepConj_emp _)) ?_
                  refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env1b hEnv1b => ?_
                  have hAllocArgs : envGetList env1b [4, 2] =
                      [.int .w64 (BitVec.ofNat 64 (bs.length + 1)), .int .w64 1#64] := by
                    subst hEnv1b; subst hEnv1a
                    simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt, envGetList,
                      envGet, List.reverse, List.reverseAux, List.getD, BitVec.zero_or]
                  have hReqNat : (BitVec.ofNat 64 (bs.length + 1)).toNat = bs.length + 1 := by
                    have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
                    rw [BitVec.toNat_ofNat, hp]; exact Nat.mod_eq_of_lt (by omega)
                  refine Entails.trans
                    (Q := allocV4.pre (envGetList env1b [4, 2]) ∗
                      (ptsTo srcPtr dq bs ∗ sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24)) ?_ ?_
                  · rw [hAllocArgs]; dsimp only [allocV4]
                    refine Entails.trans
                      (by sep_perm : _ ⊢
                        heapIn ∗ (ptsTo srcPtr dq bs ∗ sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24)) ?_
                    refine sepConj_mono_left _ (pure_sepConj_intro_left ?_ Entails.rfl)
                    rw [hReqNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
                    exact ⟨by omega, h62, by decide, by omega, hcan⟩
                  · refine wpOps_cons_call_erased _ _ _ _ 1 (ccId_gpr 2 1) [4, 2] _ env1b _
                      allocV4 _ (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) fun allocRets => ?_
                    rw [hAllocArgs]
                    rcases allocRets with _ | ⟨ar0, _ | _⟩
                    · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                    · cases ar0 with
                      | int arw bufPtr => cases arw with
                        | w64 =>
                          dsimp only [allocV4]
                          rw [hReqNat]
                          refine Entails.trans
                            (by sep_perm : _ ⊢
                              ⌜bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
                                bufPtr.toNat + (bs.length + 1) ≤ USER_VA_LIMIT ∧
                                bufPtr.toNat + (bs.length + 1) ≤ 2 ^ 64⌝ ∗
                              ptsTo srcPtr dq bs ∗ sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24 ∗
                              ptsToUninit bufPtr (bs.length + 1) ∗
                              block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1)) ?_
                          refine pure_sepConj_elim_left fun ⟨hbuf_nz, hbuf_al, hbuf_va, hbuf_64⟩ => ?_
                          have hbuf_63 : bufPtr.toNat + (bs.length + 1) < 2 ^ 63 :=
                            Nat.lt_of_le_of_lt hbuf_va (by decide)
                          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env1c hEnv1c => ?_
                          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          subst hEnv1c; subst hEnv1b; subst hEnv1a
                          have hbuf_eq0 : (bufPtr == 0#64) = false := beq_eq_false_iff_ne.mpr hbuf_nz
                          simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
                            Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                            List.cons_append, List.nil_append, List.getD, List.getElem?_cons_zero,
                            List.getElem?_cons_succ, Option.getD_some, List.map, Val.asBool,
                            ↓reduceDIte, BitVec.zero_or, hbuf_eq0, Bool.false_eq_true, ↓reduceIte]
                          -- Shared Block 10 handler
                          have hBlk10 : ∀ tagBv nulIdxBv : BitVec 64,
                              (match Pure.findFirstByte bs 0#8 with
                               | none => tagBv = 0#64
                               | some nulIdx => tagBv = 1#64 ∧ nulIdxBv = BitVec.ofNat 64 nulIdx) →
                              (ptsTo srcPtr dq bs ∗
                                (sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24 ∗
                                  ptsTo bufPtr .full bs ∗
                                  ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                  block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ⊢
                                wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 }
                                  cstringSpecNewStr_l2 ab
                                  (fun rets => |==> ((⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗
                                    match ([Val.int .w64 srcPtr, Val.int .w64 (BitVec.ofNat 64 bs.length), Val.int .w64 sretPtr] : List Val), rets with
                                    | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 x8], [] => postOf x8
                                    | _, _ => ⌜False⌝))
                                  (fun rets => |==> ((⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗
                                    match ([Val.int .w64 srcPtr, Val.int .w64 (BitVec.ofNat 64 bs.length), Val.int .w64 sretPtr] : List Val), rets with
                                    | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 x8], [] => postOf x8
                                    | _, _ => ⌜False⌝))
                                  (fun out _ => onExit out) 10
                                  [.int .w64 tagBv, .int .w64 nulIdxBv, .int .w64 sretPtr,
                                   .int .w64 (BitVec.ofNat 64 (bs.length + 1)),
                                   .int .w64 (BitVec.ofNat 64 bs.length), .int .w64 bufPtr] := by
                            intro tagBv nulIdxBv htag
                            refine cstringSpecNew_blk10_wp (fromVecV4 := fromVecV4)
                              (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ab 0, bufPtr, rfl⟩))))
                              rfl hab0_bnd hmax hbuf_nz hbuf_al hbuf_63 htag ?_ ?_
                            · intro hnone
                              refine Entails.trans (hOkBranch sretPtr bufPtr hnone) ?_
                              refine sepConj_mono_right _ (sepImp_intro ?_)
                              dsimp only
                              refine Entails.trans
                                (by sep_perm : _ ⊢
                                  (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗
                                  (((ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
                                     ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                                     ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                                     ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗
                                     heapOut (bs.length + 1)) -∗ postOf sretPtr) ∗
                                   (ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
                                    ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                                    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                                    ptsTo srcPtr dq bs ∗ RustCStringAt block bufPtr bs maxReq ∗
                                    heapOut (bs.length + 1)))) ?_
                              exact sepConj_mono_right _ (sepImp_elim Entails.rfl)
                            · intro nulIdx hsome
                              refine Entails.trans (hErrBranch sretPtr bufPtr nulIdx hsome) ?_
                              refine sepConj_mono_right _ (sepImp_intro ?_)
                              dsimp only
                              refine Entails.trans
                                (by sep_perm : _ ⊢
                                  (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24 ∗ emp) ∗
                                  (((ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                                     ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                                     ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                                     ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 nulIdx) ∗
                                     ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
                                     ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                     block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1)) -∗
                                    postOf sretPtr) ∗
                                   (ptsToU64 sretPtr .full (BitVec.ofNat 64 (bs.length + 1)) ∗
                                    ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
                                    ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
                                    ptsToU64 (sretPtr + 24#64) .full (BitVec.ofNat 64 nulIdx) ∗
                                    ptsTo srcPtr dq bs ∗ ptsTo bufPtr .full bs ∗
                                    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                    block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1)))) ?_
                              exact sepConj_mono_right _ (sepImp_elim Entails.rfl)
                          -- Split allocated buffer into bs.length + 1
                          have hSplitBuf : ptsToUninit bufPtr (bs.length + 1) =
                              (ptsToUninit bufPtr bs.length ∗
                               ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1) :=
                            ptsToUninit_add (addr := bufPtr) (m := bs.length) (n := 1) (by omega)
                          rw [hSplitBuf]
                          -- Block 2: check bs.length == 0
                          refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 2 _ _ rfl _ ?_
                          refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env2 hEnv2 => ?_
                          refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                          subst hEnv2
                          simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred, argAt,
                            Val.asInt, envGetList, envGet, List.reverse, List.reverseAux,
                            List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
                            Option.getD_some, List.map, Val.asBool, ↓reduceDIte, BitVec.zero_or]
                          by_cases hlen0 : bs.length = 0
                          · -- Block 8 -> Block 10 (bs = [])
                            obtain rfl : bs = [] := List.eq_nil_of_length_eq_zero hlen0
                            simp only [List.length_nil, show (BitVec.ofNat 64 0 == 0#64) = true from rfl,
                              ↓reduceIte]
                            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 8 _ _ rfl _ ?_
                            refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env8 hEnv8 => ?_
                            refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                            refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                            subst hEnv8
                            simp only [evalPureOps, evalCorePureOp, envGetList, envGet,
                              List.reverse, List.reverseAux, List.getD, List.getElem?_cons_zero,
                              List.getElem?_cons_succ, Option.getD_some, List.map]
                            have hEmptyBuf : ptsToUninit bufPtr 0 = ptsTo bufPtr .full [] := by
                              rw [ptsToUninit_zero, ptsTo_nil]
                            rw [hEmptyBuf]
                            exact Entails.trans (by sep_perm) (hBlk10 0#64 0#64 rfl)
                          · -- Block 3: call memcpy(bufPtr, srcPtr, bs.length), branch on bs.length > 15
                            have hlen_ne0 : (BitVec.ofNat 64 bs.length == 0#64) = false := by
                              refine beq_eq_false_iff_ne.mpr fun h => hlen0 ?_
                              have := congrArg BitVec.toNat h
                              have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
                              simp only [BitVec.toNat_ofNat, hp,
                                Nat.mod_eq_of_lt (show bs.length < 18446744073709551616 by omega),
                                show (0#64 : BitVec 64).toNat = 0 from rfl] at this
                              exact this
                            simp only [hlen_ne0, Bool.false_eq_true, ↓reduceIte]
                            refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 3 _ _ rfl _ ?_
                            refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env3a hEnv3a => ?_
                            have hMemcpyArgs : envGetList env3a [4, 2, 0] =
                                [.int .w64 bufPtr, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
                              subst hEnv3a
                              simp [evalPureOps, evalCorePureOp, evalBinOp, argAt, Val.asInt,
                                envGetList, envGet, List.reverse, List.reverseAux, List.getD,
                                BitVec.zero_or]
                            have hLenNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
                              have hp : (2 ^ 64 : Nat) = 18446744073709551616 := rfl
                              rw [BitVec.toNat_ofNat, hp]; exact Nat.mod_eq_of_lt (by omega)
                            refine Entails.trans
                              (Q := memcpyV4.pre (envGetList env3a [4, 2, 0]) ∗
                                (sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24 ∗
                                  ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                  block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_ ?_
                            · rw [hMemcpyArgs]; dsimp only [memcpyV4]
                              rw [hLenNat]
                              refine Entails.trans
                                (by sep_perm : _ ⊢
                                  (ptsToUninit bufPtr bs.length ∗ ptsTo srcPtr dq bs) ∗
                                  (sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24 ∗
                                    ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                    block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_
                              exact sepConj_mono_left _
                                (pure_sepConj_intro_left ⟨rfl, by omega, hsrc_bnd⟩ Entails.rfl)
                            · refine wpOps_cons_call_erased _ _ _ _ 2 (ccId_gpr 3 1) [4, 2, 0] _
                                env3a _ memcpyV4 _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
                                fun mcRets => ?_
                              rw [hMemcpyArgs]
                              rcases mcRets with _ | ⟨mr0, _ | _⟩
                              · dsimp only [memcpyV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                              · cases mr0 with
                                | int mrw mrVal => cases mrw with
                                  | w64 =>
                                    dsimp only [memcpyV4]
                                    refine Entails.trans
                                      (by sep_perm : _ ⊢
                                        ⌜mrVal = bufPtr⌝ ∗
                                        (ptsTo srcPtr dq bs ∗
                                          (sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24 ∗
                                            ptsTo bufPtr .full bs ∗
                                            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                            block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1)))) ?_
                                    refine pure_sepConj_elim_left fun _ => ?_
                                    refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env3b hEnv3b => ?_
                                    refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                                    refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                                    subst hEnv3b; subst hEnv3a
                                    simp only [evalPureOps, evalCorePureOp, evalBinOp, evalCmpPred,
                                      argAt, Val.asInt, envGetList, envGet, List.reverse,
                                      List.reverseAux, List.cons_append, List.nil_append, List.getD,
                                      List.getElem?_cons_zero, List.getElem?_cons_succ,
                                      Option.getD_some, List.map, Val.asBool, ↓reduceDIte,
                                      BitVec.zero_or]
                                    by_cases hgt15 : 15 < bs.length
                                    · -- Block 9: call memchr_aligned(0, srcPtr, bs.length) -> Block 10
                                      have hugt : (15#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = true := by
                                        rw [BitVec.ult, hLenNat]
                                        change decide (15 < bs.length) = true
                                        simp [hgt15]
                                      simp only [hugt, ↓reduceIte]
                                      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 9 _ _ rfl _ ?_
                                      refine wpOps_skipPure (ops := _) (pures := _) (rest := _) rfl fun env9a hEnv9a => ?_
                                      have hMemchrArgs : envGetList env9a [4, 2, 0] =
                                          [.int .w64 0#64, .int .w64 srcPtr, .int .w64 (BitVec.ofNat 64 bs.length)] := by
                                        subst hEnv9a
                                        simp [evalPureOps, evalCorePureOp, evalBinOp, argAt,
                                          Val.asInt, envGetList, envGet, List.reverse,
                                          List.reverseAux, List.getD, BitVec.zero_or]
                                      refine Entails.trans
                                        (Q := memchrV4.pre (envGetList env9a [4, 2, 0]) ∗
                                          (sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24 ∗
                                            ptsTo bufPtr .full bs ∗
                                            ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                            block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1))) ?_ ?_
                                      · rw [hMemchrArgs]; dsimp only [memchrV4]
                                        exact sepConj_mono_left _ (pure_sepConj_intro_left
                                          ⟨rfl, rfl, by omega, hsrc_bnd, by omega⟩ Entails.rfl)
                                      · refine wpOps_cons_call_erased _ _ _ _ 3 (ccId_gpr 3 2) [4, 2, 0] _
                                          env9a _ memchrV4 _ (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))))
                                          fun mchrRets => ?_
                                        rw [hMemchrArgs]
                                        rcases mchrRets with _ | ⟨cr0, _ | ⟨cr1, _ | _⟩⟩
                                        · dsimp only [memchrV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                        · dsimp only [memchrV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                        · cases cr0 with
                                          | int cw0 tagBv => cases cw0 with
                                            | w64 =>
                                              cases cr1 with
                                              | int cw1 nulIdxBv => cases cw1 with
                                                | w64 =>
                                                  dsimp only [memchrV4]
                                                  refine Entails.trans
                                                    (by sep_perm : _ ⊢
                                                      ⌜Option.casesOn (Pure.findFirstByte bs ((0#64 : BitVec 64).truncate 8))
                                                        (tagBv = 0#64) (fun idx => tagBv = 1#64 ∧ nulIdxBv = BitVec.ofNat 64 idx)⌝ ∗
                                                      (ptsTo srcPtr dq bs ∗
                                                        (sretPreOf sretPtr ∗ ptsToUninit (ab 0) 24 ∗
                                                          ptsTo bufPtr .full bs ∗
                                                          ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) 1 ∗
                                                          block bufPtr (bs.length + 1) ∗ heapOut (bs.length + 1)))) ?_
                                                  refine pure_sepConj_elim_left fun hopt => ?_
                                                  refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                                                  refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                                                  subst hEnv9a
                                                  simp only [evalPureOps, evalCorePureOp, evalBinOp,
                                                    argAt, Val.asInt, envGetList, envGet,
                                                    List.reverse, List.reverseAux, List.cons_append,
                                                    List.nil_append, List.getD,
                                                    List.getElem?_cons_zero, List.getElem?_cons_succ,
                                                    Option.getD_some, List.map, ↓reduceDIte,
                                                    BitVec.zero_or]
                                                  exact hBlk10 tagBv nulIdxBv (by
                                                    have htr : (0#64 : BitVec 64).truncate 8 = 0#8 := rfl
                                                    rw [htr] at hopt
                                                    cases hfb : Pure.findFirstByte bs 0#8 with
                                                    | none => rw [hfb] at hopt; exact hopt
                                                    | some i => rw [hfb] at hopt; exact hopt)
                                                | _ => dsimp only [memchrV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                              | _ => dsimp only [memchrV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                            | _ => dsimp only [memchrV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                          | _ => dsimp only [memchrV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                        · dsimp only [memchrV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                    · -- Block 4 -> Block 5 scalar loop (1 ≤ bs.length ≤ 15)
                                      have hugt : (15#64 : BitVec 64).ult (BitVec.ofNat 64 bs.length) = false := by
                                        rw [BitVec.ult, hLenNat]
                                        change decide (15 < bs.length) = false
                                        simp [hgt15]
                                      simp only [hugt, Bool.false_eq_true, ↓reduceIte]
                                      refine wpBlockTerm_step_erased _ _ _ _ _ _ _ 4 _ _ rfl _ ?_
                                      refine wpOps_skipPure (ops := _) (pures := _) (rest := []) rfl fun env4 hEnv4 => ?_
                                      refine ProofLib.V4.Tactics.wpOps_nil_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                                      refine ProofLib.V4.Tactics.wpTerm_br_erased (A := ProofLib.Arm64.V4.arm64V4Arch) ?_
                                      subst hEnv4
                                      simp only [evalPureOps, evalCorePureOp, envGetList, envGet,
                                        List.reverse, List.reverseAux, List.getD,
                                        List.getElem?_cons_zero, List.getElem?_cons_succ,
                                        Option.getD_some, List.map]
                                      exact cstringSpecNew_blk5_loop_wp (by omega) hBlk10
                                        bs.length 0 (by omega) (by omega) rfl
                                  | _ => dsimp only [memcpyV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                                | _ => dsimp only [memcpyV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                              · dsimp only [memcpyV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                        | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                      | _ => dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                    · dsimp only [allocV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
                · dsimp only [shimV4]; exact Entails.trans (sepConj_elim_right _ _) (false_elim _)
              | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
            | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
          | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
        | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
      | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
    | _ => exact Entails.trans (sepConj_elim_left _ _) (false_elim _)
  · exact Entails.trans (sepConj_elim_left _ _) (false_elim _)

/-- ProofLib V4 verification of `CString::new::<&str>::spec_new_impl` (general 32-byte
    `Result<CString, NulError>` contract over arbitrary allocator pool `(heapIn, heapOut, block,
    canAlloc)`). -/
theorem cstring_spec_new_str_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allocStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom pl)
    (hven_shim : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0x2c = none)
    (hven_alloc : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0x3c = none)
    (hven_memcpy : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0x58 = none)
    (hven_memchr : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0xa4 = none)
    (hven_fromVec : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0xdc = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmemchr : AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned")
      ctx (memchrAlignedSpec srcPtr dq bs))
    (hfromVec : ∀ vecPtr bufPtr : BitVec 64, AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked")
      ctx (cstringFromVecExactSpec block vecPtr bufPtr bs maxReq)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id)
      ctx (cstringSpecNewImplSpec heapIn heapOut block canAlloc srcPtr dq bs allocStackNeed maxReq) := by
  have hcore := cstringSpecNew_wp_core heapIn heapOut block canAlloc srcPtr dq bs allocStackNeed
    maxReq (fun sretPtr => ptsToUninit sretPtr 32)
    (fun sretPtr => ptsTo srcPtr dq bs ∗ RustCStringResultAt block sretPtr bs maxReq ∗
      heapOut (bs.length + 1))
    hcode hven_shim hven_alloc hven_memcpy hven_memchr hven_fromVec
    hshim halloc hmemcpy hmemchr hfromVec
    (fun sretPtr bufPtr hnone => by
      rw [ptsToUninit_split_32_24_8 sretPtr]
      refine sepConj_mono_right _ (sepImp_intro ?_)
      unfold RustCStringResultAt
      rw [hnone]; dsimp only
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufPtr)))
      sep_perm)
    (fun sretPtr bufPtr nulIdx hsome => by
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      unfold RustCStringResultAt
      rw [hsome]; dsimp only
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufPtr)))
      sep_perm)
  refine AbiCallOk.conseq (spec :=
      { stackNeed := 96 + Nat.max allocStackNeed 80
        pre := fun rb =>
          ⌜rb.x0 = srcPtr ∧
            rb.x1 = BitVec.ofNat 64 bs.length ∧
            bs.length + 1 ≤ maxReq ∧
            bs.length + 1 ≤ 2 ^ 62 ∧
            srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
            canAlloc (bs.length + 1) 1⌝ ∗
          ptsTo srcPtr dq bs ∗
          ptsToUninit rb.x8 32 ∗
          heapIn
        post := fun rb _ =>
          ptsTo srcPtr dq bs ∗ RustCStringResultAt block rb.x8 bs maxReq ∗ heapOut (bs.length + 1) })
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hcore
  dsimp only [cstringSpecNewImplSpec]
  refine pure_sepConj_elim_left fun ⟨hx0, hx1, hmax, h62, hsrc, _, hcan⟩ => ?_
  exact pure_sepConj_intro_left ⟨hx0, hx1, hmax, h62, hsrc, hcan⟩ Entails.rfl

/-- ProofLib V4 verification of `CString::new::<&str>::spec_new_impl` specialized to NUL-free
    inputs (`0#8 ∉ bs`), requiring only a 24-byte `sret` slot (`[sret + 24 .. sret + 32)`
    untouched). -/
theorem cstring_spec_new_str_no_nul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allocStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom pl)
    (hven_shim : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0x2c = none)
    (hven_alloc : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0x3c = none)
    (hven_memcpy : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0x58 = none)
    (hven_memchr : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0xa4 = none)
    (hven_fromVec : pl.veneerAt
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id 0xdc = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmemchr : AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned")
      ctx (memchrAlignedSpec srcPtr dq bs))
    (hfromVec : ∀ vecPtr bufPtr : BitVec 64, AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked")
      ctx (cstringFromVecExactSpec block vecPtr bufPtr bs maxReq)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id)
      ctx (cstringSpecNewImplNoNulSpec heapIn heapOut block canAlloc srcPtr dq bs allocStackNeed maxReq) := by
  have hcore := cstringSpecNew_wp_core heapIn heapOut block canAlloc srcPtr dq bs allocStackNeed
    maxReq (fun sretPtr => ⌜0#8 ∉ bs⌝ ∗ ptsToUninit sretPtr 24)
    (fun sretPtr => ptsTo srcPtr dq bs ∗ RustCStringOkAt block sretPtr bs maxReq ∗
      heapOut (bs.length + 1))
    hcode hven_shim hven_alloc hven_memcpy hven_memchr hven_fromVec
    hshim halloc hmemcpy hmemchr hfromVec
    (fun sretPtr bufPtr _ => by
      refine pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans (Entails.of_eq (sepConj_emp _).symm) ?_
      refine sepConj_mono_right _ (sepImp_intro ?_)
      unfold RustCStringOkAt
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _ (sepExists_intro _ bufPtr)))
      sep_perm)
    (fun _ _ nulIdx hsome => by
      refine pure_sepConj_elim_left fun hno => ?_
      have hnone := (findFirstByte_eq_none_iff_not_mem bs 0#8).mpr hno
      rw [hnone] at hsome; cases hsome)
  refine AbiCallOk.conseq (spec :=
      { stackNeed := 96 + Nat.max allocStackNeed 80
        pre := fun rb =>
          ⌜rb.x0 = srcPtr ∧
            rb.x1 = BitVec.ofNat 64 bs.length ∧
            bs.length + 1 ≤ maxReq ∧
            bs.length + 1 ≤ 2 ^ 62 ∧
            srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
            canAlloc (bs.length + 1) 1⌝ ∗
          ptsTo srcPtr dq bs ∗
          (⌜0#8 ∉ bs⌝ ∗ ptsToUninit rb.x8 24) ∗
          heapIn
        post := fun rb _ =>
          ptsTo srcPtr dq bs ∗ RustCStringOkAt block rb.x8 bs maxReq ∗ heapOut (bs.length + 1) })
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.rfl) hcore
  dsimp only [cstringSpecNewImplNoNulSpec]
  refine pure_sepConj_elim_left fun ⟨hno, hx0, hx1, hmax, h62, hsrc, _, hcan⟩ => ?_
  refine pure_sepConj_intro_left ⟨hx0, hx1, hmax, h62, hsrc, hcan⟩ ?_
  refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
  exact pure_sepConj_intro_left hno Entails.rfl

private theorem cstringSpecNewBytes_loaded_eq (pl : LinkPlacement)
    (hven : ∀ off,
      pl.veneerAt rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id off = none) :
    CodeAtomLoaded
      rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom pl =
      CodeAtomLoaded
        rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom
        (remapAtomIdPl pl
          rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id
          rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id) := by
  refine codeAtomLoaded_branch26_map_eq
    rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom
    rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom pl
    (remapAtomIdPl pl
      rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id) id
    rfl rfl (by simp [remapAtomIdPl])
    (by simp [List.map_id]; rfl)
    (by
      intro r hr
      have hmem : r ∈ rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.relocs := by
        have hrel :
            rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.relocs =
            rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.relocs := by
          decide
        rwa [← hrel]
      have : r ∈ [
          { offset := 0x2c, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
          { offset := 0x3c, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
          { offset := 0x58, kind := .call26,
            target := .sym "memcpy" false, addend := 0 },
          { offset := 0xa4, kind := .call26,
            target := .sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned" false, addend := 0 },
          { offset := 0xdc, kind := .call26,
            target := .sym "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked" false, addend := 0 },
          { offset := 0x110, kind := .call26,
            target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
          { offset := 0x124, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
          { offset := 0x12c, kind := .call26,
            target := .sym "_Unwind_Resume" false, addend := 0 }] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inl rfl)
    (by
      intro r hr
      have hmem : r ∈ rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.relocs := by
        have hrel :
            rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.relocs =
            rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.relocs := by
          decide
        rwa [← hrel]
      have : r ∈ [
          { offset := 0x2c, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
          { offset := 0x3c, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 },
          { offset := 0x58, kind := .call26,
            target := .sym "memcpy" false, addend := 0 },
          { offset := 0xa4, kind := .call26,
            target := .sym "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned" false, addend := 0 },
          { offset := 0xdc, kind := .call26,
            target := .sym "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked" false, addend := 0 },
          { offset := 0x110, kind := .call26,
            target := .sym "_RNvNtCshlmZ2E5RoO1_5alloc7raw_vec12handle_error" false, addend := 0 },
          { offset := 0x124, kind := .call26,
            target := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false, addend := 0 },
          { offset := 0x12c, kind := .call26,
            target := .sym "_Unwind_Resume" false, addend := 0 }] := hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨rfl, rfl, by simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, remapAtomIdPl],
               by simp [LinkPlacement.isUndefWeakTarget]⟩)
    hven (fun _ => by simp [remapAtomIdPl])

/-- Zero-duplication verification of `CString::new::<&[u8]>::spec_new_impl` (general 32-byte
    `Result<CString, NulError>`), transferred from `cstring_spec_new_str_atom_ok`. -/
theorem cstring_spec_new_bytes_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allocStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom pl)
    (hven : ∀ off,
      pl.veneerAt rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmemchr : AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned")
      ctx (memchrAlignedSpec srcPtr dq bs))
    (hfromVec : ∀ vecPtr bufPtr : BitVec 64, AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked")
      ctx (cstringFromVecExactSpec block vecPtr bufPtr bs maxReq)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id)
      ctx (cstringSpecNewImplSpec heapIn heapOut block canAlloc srcPtr dq bs allocStackNeed maxReq) := by
  let pl' := remapAtomIdPl pl
    rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id
    rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom pl' := by
    rwa [← cstringSpecNewBytes_loaded_eq pl hven]
  have hres := cstring_spec_new_str_atom_ok (pl := pl') heapIn heapOut block canAlloc srcPtr dq bs
    allocStackNeed maxReq hcode'
    (by simp [pl', remapAtomIdPl]) (by simp [pl', remapAtomIdPl]) (by simp [pl', remapAtomIdPl])
    (by simp [pl', remapAtomIdPl]) (by simp [pl', remapAtomIdPl])
    hshim halloc hmemcpy hmemchr hfromVec
  simpa [pl', remapAtomIdPl] using hres

/-- Zero-duplication verification of `CString::new::<&[u8]>::spec_new_impl` specialized to NUL-free
    inputs (`0#8 ∉ bs`, 24-byte `sret`), transferred from `cstring_spec_new_str_no_nul_atom_ok`. -/
theorem cstring_spec_new_bytes_no_nul_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heapIn : SepProp) (heapOut : Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (canAlloc : Nat → Nat → Prop) (srcPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (allocStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded
      rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom pl)
    (hven : ∀ off,
      pl.veneerAt rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      ctx (rustAllocPoolSpec heapIn heapOut block canAlloc allocStackNeed))
    (hmemcpy : AbiCallOk onExit (pl.symAddr "memcpy") ctx (memcpyUninitSpec dq bs))
    (hmemchr : AbiCallOk onExit
      (pl.symAddr "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr14memchr_aligned")
      ctx (memchrAlignedSpec srcPtr dq bs))
    (hfromVec : ∀ vecPtr bufPtr : BitVec 64, AbiCallOk onExit
      (pl.symAddr "_RNvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB4_7CString19__from_vec_unchecked")
      ctx (cstringFromVecExactSpec block vecPtr bufPtr bs maxReq)) :
    AbiCallOk onExit
      (pl.atomAddr
        rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id)
      ctx (cstringSpecNewImplNoNulSpec heapIn heapOut block canAlloc srcPtr dq bs allocStackNeed maxReq) := by
  let pl' := remapAtomIdPl pl
    rNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_implAtom.id
    rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom.id
  have hcode' : ctx ⊢ CodeAtomLoaded
      rNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_implAtom pl' := by
    rwa [← cstringSpecNewBytes_loaded_eq pl hven]
  have hres := cstring_spec_new_str_no_nul_atom_ok (pl := pl') heapIn heapOut block canAlloc
    srcPtr dq bs allocStackNeed maxReq hcode'
    (by simp [pl', remapAtomIdPl]) (by simp [pl', remapAtomIdPl]) (by simp [pl', remapAtomIdPl])
    (by simp [pl', remapAtomIdPl]) (by simp [pl', remapAtomIdPl])
    hshim halloc hmemcpy hmemchr hfromVec
  simpa [pl', remapAtomIdPl] using hres

#derive_fn_specs sym "_RNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_impl"
  from cstring_spec_new_str_atom_ok as cstring_spec_new_str_sym_ok

#derive_fn_specs sym "_RNvXs0_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtBa_7CString3newReNtB5_11SpecNewImpl13spec_new_impl"
  from cstring_spec_new_str_no_nul_atom_ok as cstring_spec_new_str_no_nul_sym_ok

#derive_fn_specs sym "_RNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_impl"
  from cstring_spec_new_bytes_atom_ok as cstring_spec_new_bytes_sym_ok

#derive_fn_specs sym "_RNvXs_NvMs_NtNtCshlmZ2E5RoO1_5alloc3ffi5c_strNtB9_7CString3newRShNtB4_11SpecNewImpl13spec_new_impl"
  from cstring_spec_new_bytes_no_nul_atom_ok as cstring_spec_new_bytes_no_nul_sym_ok

end VerifiedLibraries.RustStd

end
