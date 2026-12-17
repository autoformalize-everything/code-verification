/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Pure.StrSearchPure

import ProofLib.IPM
import ProofLib.Solvers
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNewV4

/-!
# `core::str::pattern::StrSearcher::new` Single-Byte Needle (`VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNew`)

Separation-logic ownership predicates and verified V2 `CallSpec` / `FnSpecAt` contract for
`core::str::pattern::StrSearcher::new` on arbitrary single-byte needles `[b]`, proved via
ProofLib V4 (`StrSearcherNewV4`):
1. `TwoWaySearcherOwn` — 104-byte (`0x68`) ownership of `StrSearcher::TwoWay` (`tag = 1`).
2. `SearchStepOwn` — 24-byte `sret` ownership of `core::str::pattern::SearchStep`, with `@[simp]`
   unfolding lemmas.
3. `bcmpCallSpec` — self-contained V2 `CallSpec` for `bcmp(p1, p2, len) -> i32`.
4. `twoWaySingleByteInit`, `coreStrSearcherNewSingleByteSpec`, `coreStrSearcherNew_single_byte_ok`,
   and `@[fn_spec]` `coreStrSearcherNew_single_byte_sym_ok`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.IPM
open AtomSep.ObjLink
open AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.RustStd.StrV4

/-! ## 1. Ownership Predicates & Specifications -/

/-- Mangled symbol name for `core::str::pattern::StrSearcher::new`. -/
abbrev coreStrSearcherNewSym : String :=
  "_RNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3new"

/-- Separation-logic ownership of a 104-byte (`0x68`) `StrSearcher::TwoWay` struct (`tag = 1`) at `p`. -/
@[expose] def TwoWaySearcherOwn (p : BitVec 64) (st : Pure.TwoWaySearcherState) : SepProp :=
  ptsTo p .full (leBytes64 1#64) ∗
  ptsTo (p + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 st.critPos)) ∗
  ptsTo (p + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 st.critPosBack)) ∗
  ptsTo (p + 0x18#64) .full (leBytes64 (BitVec.ofNat 64 st.period)) ∗
  ptsTo (p + 0x20#64) .full (leBytes64 st.byteset) ∗
  ptsTo (p + 0x28#64) .full (leBytes64 (BitVec.ofNat 64 st.position)) ∗
  ptsTo (p + 0x30#64) .full (leBytes64 (BitVec.ofNat 64 st.end_)) ∗
  ptsTo (p + 0x38#64) .full (leBytes64 st.memory) ∗
  ptsTo (p + 0x40#64) .full (leBytes64 st.memoryBack) ∗
  ptsTo (p + 0x48#64) .full (leBytes64 st.hayPtr) ∗
  ptsTo (p + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 st.hayLen)) ∗
  ptsTo (p + 0x58#64) .full (leBytes64 st.needlePtr) ∗
  ptsTo (p + 0x60#64) .full (leBytes64 (BitVec.ofNat 64 st.needleLen))

/-- Ownership of a 24-byte `core::str::pattern::SearchStep` written to `sretPtr`. -/
@[expose] def SearchStepOwn (sretPtr : BitVec 64) : Pure.SearchStep → SepProp
  | .match_ a b =>
      ptsTo sretPtr .full (leBytes64 0#64) ∗
      ptsTo (sretPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 a)) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 b))
  | .reject a b =>
      ptsTo sretPtr .full (leBytes64 1#64) ∗
      ptsTo (sretPtr + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 a)) ∗
      ptsTo (sretPtr + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 b))
  | .done =>
      ptsTo sretPtr .full (leBytes64 2#64) ∗
      ptsToUninit (sretPtr + 0x08#64) 16

@[simp] theorem SearchStepOwn_match (p : BitVec 64) (a b : Nat) :
    SearchStepOwn p (.match_ a b) =
      (ptsTo p .full (leBytes64 0#64) ∗
       ptsTo (p + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 a)) ∗
       ptsTo (p + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 b))) := by
  rfl

@[simp] theorem SearchStepOwn_reject (p : BitVec 64) (a b : Nat) :
    SearchStepOwn p (.reject a b) =
      (ptsTo p .full (leBytes64 1#64) ∗
       ptsTo (p + 0x08#64) .full (leBytes64 (BitVec.ofNat 64 a)) ∗
       ptsTo (p + 0x10#64) .full (leBytes64 (BitVec.ofNat 64 b))) := by
  rfl

@[simp] theorem SearchStepOwn_done (p : BitVec 64) :
    SearchStepOwn p .done =
      (ptsTo p .full (leBytes64 2#64) ∗ ptsToUninit (p + 0x08#64) 16) := by
  rfl

/-- V2 `CallSpec` for `bcmp(p1, p2, len) -> i32` (`w0 = 0 ↔ bs1 = bs2`). -/
@[expose] def bcmpCallSpec (p1 p2 : BitVec 64) (dq1 dq2 : Dfrac)
    (bs1 bs2 : List (BitVec 8)) : CallSpec :=
  { sig := CallSig.c 3 1 0,
    pre := fun args =>
      let a0 := CallSpec.a64 args 0
      let a1 := CallSpec.a64 args 1
      let a2 := CallSpec.a64 args 2
      ⌜a0 = p1 ∧ a1 = p2 ∧ a2.toNat = bs1.length ∧ bs1.length = bs2.length ∧
        p1.toNat + bs1.length ≤ 2 ^ 64 ∧ p2.toNat + bs2.length ≤ 2 ^ 64⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2,
    post := fun _ rets =>
      let r0 := (CallSpec.a64 rets 0).truncate 32
      ⌜r0 = 0#32 ↔ bs1 = bs2⌝ ∗
      ptsTo p1 dq1 bs1 ∗ ptsTo p2 dq2 bs2 }

/-- Initial `TwoWaySearcherState` constructed by `StrSearcher::new` for any 1-byte needle `[b]`. -/
@[expose] def twoWaySingleByteInit (hayPtr needlePtr : BitVec 64) (hayLen : Nat) (b : BitVec 8) :
    Pure.TwoWaySearcherState :=
  { critPos := 0, critPosBack := 1, period := 1,
    byteset := 1#64 <<< (b.toNat % 64),
    position := 0, end_ := hayLen,
    memory := 0#64, memoryBack := 1#64,
    hayPtr := hayPtr, hayLen := hayLen,
    needlePtr := needlePtr, needleLen := 1 }

/-- V2 `CallSpec` for `StrSearcher::new(sret, hayPtr, hayLen, needlePtr, 1)` on any 1-byte needle `[b]`. -/
@[expose] def coreStrSearcherNewSingleByteSpec
    (sretPtr hayPtr needlePtr : BitVec 64) (dqNeedle : Dfrac) (hayLen : Nat) (b : BitVec 8) : CallSpec :=
  CallSpec.sret4 (stackNeed := 112)
    (pre := fun sret x0 x1 x2 x3 =>
      ⌜sret = sretPtr ∧ x0 = hayPtr ∧ x1 = BitVec.ofNat 64 hayLen ∧
       x2 = needlePtr ∧ x3 = 1#64 ∧
       hayLen < 2 ^ 64 ∧ needlePtr.toNat + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo needlePtr dqNeedle [b] ∗
      ptsToUninit sretPtr 104)
    (post := fun _ _ _ _ _ =>
      ptsTo needlePtr dqNeedle [b] ∗
      TwoWaySearcherOwn sretPtr (twoWaySingleByteInit hayPtr needlePtr hayLen b))

/-! ## 2. Private V4 Stepping & Epilogue Helpers -/

private theorem wpOps_store_sret_uninit {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → SepProp} {a : BitVec 64} {n : Nat} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (F ∗ ptsTo a .full (Val.encodeLE w (envGet env valVar))) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k)
    (hn : n = w.bytes := by rfl) :
    (ptsToUninit a n ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k := by
  subst hn
  exact wpOps_store_uninit_erased (A := arm64V4Arch) hAddr
    (Entails.trans (Entails.of_eq (sepConj_comm _ _)) hCont)

private theorem ptsToUninit_104_split (p : BitVec 64) :
    ptsToUninit p 104 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗
       ptsToUninit (p + 0x10#64) 8 ∗ ptsToUninit (p + 0x18#64) 8 ∗
       ptsToUninit (p + 0x20#64) 8 ∗ ptsToUninit (p + 0x28#64) 8 ∗
       ptsToUninit (p + 0x30#64) 8 ∗ ptsToUninit (p + 0x38#64) 8 ∗
       ptsToUninit (p + 0x40#64) 8 ∗ ptsToUninit (p + 0x48#64) 8 ∗
       ptsToUninit (p + 0x50#64) 8 ∗ ptsToUninit (p + 0x58#64) 8 ∗
       ptsToUninit (p + 0x60#64) 8) := by
  have h0 : ptsToUninit p 104 = (ptsToUninit p 8 ∗ ptsToUninit (p + BitVec.ofNat 64 8) 96) :=
    ptsToUninit_split p 8 96 (by omega)
  have h1 : ptsToUninit (p + BitVec.ofNat 64 8) 96 =
      (ptsToUninit (p + BitVec.ofNat 64 8) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (8 + 8)) 88) :=
    ptsToUninit_split_at p 8 8 88 (by omega)
  have h2 : ptsToUninit (p + BitVec.ofNat 64 16) 88 =
      (ptsToUninit (p + BitVec.ofNat 64 16) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (16 + 8)) 80) :=
    ptsToUninit_split_at p 16 8 80 (by omega)
  have h3 : ptsToUninit (p + BitVec.ofNat 64 24) 80 =
      (ptsToUninit (p + BitVec.ofNat 64 24) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (24 + 8)) 72) :=
    ptsToUninit_split_at p 24 8 72 (by omega)
  have h4 : ptsToUninit (p + BitVec.ofNat 64 32) 72 =
      (ptsToUninit (p + BitVec.ofNat 64 32) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (32 + 8)) 64) :=
    ptsToUninit_split_at p 32 8 64 (by omega)
  have h5 : ptsToUninit (p + BitVec.ofNat 64 40) 64 =
      (ptsToUninit (p + BitVec.ofNat 64 40) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (40 + 8)) 56) :=
    ptsToUninit_split_at p 40 8 56 (by omega)
  have h6 : ptsToUninit (p + BitVec.ofNat 64 48) 56 =
      (ptsToUninit (p + BitVec.ofNat 64 48) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (48 + 8)) 48) :=
    ptsToUninit_split_at p 48 8 48 (by omega)
  have h7 : ptsToUninit (p + BitVec.ofNat 64 56) 48 =
      (ptsToUninit (p + BitVec.ofNat 64 56) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (56 + 8)) 40) :=
    ptsToUninit_split_at p 56 8 40 (by omega)
  have h8 : ptsToUninit (p + BitVec.ofNat 64 64) 40 =
      (ptsToUninit (p + BitVec.ofNat 64 64) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (64 + 8)) 32) :=
    ptsToUninit_split_at p 64 8 32 (by omega)
  have h9 : ptsToUninit (p + BitVec.ofNat 64 72) 32 =
      (ptsToUninit (p + BitVec.ofNat 64 72) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (72 + 8)) 24) :=
    ptsToUninit_split_at p 72 8 24 (by omega)
  have h10 : ptsToUninit (p + BitVec.ofNat 64 80) 24 =
      (ptsToUninit (p + BitVec.ofNat 64 80) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (80 + 8)) 16) :=
    ptsToUninit_split_at p 80 8 16 (by omega)
  have h11 : ptsToUninit (p + BitVec.ofNat 64 88) 16 =
      (ptsToUninit (p + BitVec.ofNat 64 88) 8 ∗ ptsToUninit (p + BitVec.ofNat 64 (88 + 8)) 8) :=
    ptsToUninit_split_at p 88 8 8 (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

private theorem val_decodeLE_w8 (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [Val.decodeLE]

private theorem val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = leBytes64 v := by
  rfl

private theorem shl_zext_w8_eq (b : BitVec 8) :
    (1#64 : BitVec 64) <<< ((BitVec.zeroExtend 64 b).toNat % 64) =
      1#64 <<< (b.toNat % 64) := by
  have hmod : (BitVec.zeroExtend 64 b).toNat % 64 = b.toNat % 64 := by
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    have := b.isLt; omega
  rw [hmod]

/-! ## 3. Exported Single-Byte `StrSearcher::new` Atom & `@[fn_spec]` Contracts -/

/-- Atom-level V2 contract for `core::str::pattern::StrSearcher::new` on any 1-byte needle `[b]`. -/
theorem coreStrSearcherNew_single_byte_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr hayPtr needlePtr : BitVec 64) (dqNeedle : Dfrac) (hayLen : Nat) (b : BitVec 8)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom pl)
    (hBcmp : ctx ⊢ FnSpecAt onExit (pl.symAddr "bcmp")
      (bcmpCallSpec needlePtr (needlePtr + 1#64) .discarded .discarded [] [])) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom.id)
      (coreStrSearcherNewSingleByteSpec sretPtr hayPtr needlePtr dqNeedle hayLen b) := by
  let bcmpV4 : V4CallSpec SepProp :=
    { cc := ccId_gpr 3 1
      pre := fun args =>
        ⌜args = [.int .w64 needlePtr, .int .w64 (needlePtr + 1#64), .int .w64 0#64]⌝
      post := fun _ rets =>
        ⌜∃ r0 : BitVec 64, rets = [.int .w64 r0] ∧ r0.truncate 32 = 0#32⌝ }
  have hBcmpV4 : ctx ⊢ FnSpecAt onExit (pl.symAddr "bcmp")
      (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) bcmpV4) := by
    refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := 0) (flavor := .sysv)
      (callConvToCallSig?_cc3_1 0 .sysv) (Nat.le_refl 0) ?_ ?_ (abiCallOk_of_fnSpecAt hBcmp)
    · intro rb
      change ⌜[Val.int W.w64 rb.x0, Val.int W.w64 rb.x1, Val.int W.w64 rb.x2] =
          [Val.int W.w64 needlePtr, Val.int W.w64 (needlePtr + 1#64), Val.int W.w64 0#64]⌝ ⊢
        ⌜rb.x0 = needlePtr ∧ rb.x1 = needlePtr + 1#64 ∧ rb.x2.toNat = 0 ∧ 0 = 0 ∧
          needlePtr.toNat + 0 ≤ 2 ^ 64 ∧ (needlePtr + 1#64).toNat + 0 ≤ 2 ^ 64⌝ ∗
        ptsTo needlePtr .discarded [] ∗ ptsTo (needlePtr + 1#64) .discarded []
      simp only [ptsTo_nil, sepConj_emp]
      ipm enter as [pure hargs]
      simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and] at hargs
      rcases hargs with ⟨hx0, hx1, hx2⟩
      ipm goal pure
      refine ⟨hx0, hx1, by simp [hx2], trivial, ?_, ?_⟩
      · have := needlePtr.isLt; omega
      · have := (needlePtr + 1#64).isLt; omega
    · intro rb rb'
      change ⌜rb'.x0.truncate 32 = 0#32 ↔ ([] : List (BitVec 8)) = []⌝ ∗
          ptsTo needlePtr .discarded [] ∗ ptsTo (needlePtr + 1#64) .discarded [] ⊢
        ⌜∃ r0 : BitVec 64, [Val.int W.w64 rb'.x0] = [Val.int W.w64 r0] ∧ r0.truncate 32 = 0#32⌝
      simp only [ptsTo_nil, sepConj_emp]
      ipm enter as [pure hret]
      ipm goal pure
      exact ⟨rb'.x0, rfl, hret.mpr trivial⟩
  let envCtx : Arm64EnvCtx :=
    { symAddr := fun _ => 0#64
      calls := fun sym cc spec => sym = 0 ∧ cc = ccId_gpr 3 1 ∧ spec = bcmpV4
      callsInd := fun _ _ _ => False }
  let v4Spec : V4CallSpec SepProp :=
    { cc := ccId_sret 4
      pre := fun args =>
        ⌜args = [.int .w64 hayPtr, .int .w64 (BitVec.ofNat 64 hayLen),
                 .int .w64 needlePtr, .int .w64 1#64, .int .w64 sretPtr] ∧
          hayLen < 2 ^ 64 ∧ needlePtr.toNat + 1 ≤ 2 ^ 64⌝ ∗
        ptsTo needlePtr dqNeedle [b] ∗
        ptsToUninit sretPtr 104
      post := fun _ _ =>
        ptsTo needlePtr dqNeedle [b] ∗
        TwoWaySearcherOwn sretPtr (twoWaySingleByteInit hayPtr needlePtr hayLen b) }
  have hLower : Arm64AbiLowerSoundTermNoTpidr onExit
      (pl.atomAddr rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom.id)
      ctx envCtx ccSret4 112 .sysv strSearcherNew_l2 :=
    strSearcherNew_lower_l2 onExit pl ctx envCtx hcode hven
      (fun spec hCall => by
        rcases hCall with ⟨_, _, rfl⟩
        exact hBcmpV4)
  have hAbiOk : AbiCallOk onExit
      (pl.atomAddr rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom.id)
      ctx (coreStrSearcherNewSingleByteSpec sretPtr hayPtr needlePtr dqNeedle hayLen b).toAbiSpec .sysv := by
    refine abiCallOk_of_v4_noTpidr
      (cc := ccSret4) (stackNeed := 112) (flavor := .sysv) (v4Spec := v4Spec)
      (Nat.le_refl 112)
      (fun rb => by
        change ⌜rb.x8 = sretPtr ∧ rb.x0 = hayPtr ∧ rb.x1 = BitVec.ofNat 64 hayLen ∧
            rb.x2 = needlePtr ∧ rb.x3 = 1#64 ∧
            hayLen < 2 ^ 64 ∧ needlePtr.toNat + 1 ≤ 2 ^ 64⌝ ∗
          ptsTo needlePtr dqNeedle [b] ∗ ptsToUninit sretPtr 104 ⊢
          ⌜[Val.int W.w64 rb.x0, Val.int W.w64 rb.x1, Val.int W.w64 rb.x2, Val.int W.w64 rb.x3, Val.int W.w64 rb.x8] =
              [Val.int W.w64 hayPtr, Val.int W.w64 (BitVec.ofNat 64 hayLen),
               Val.int W.w64 needlePtr, Val.int W.w64 1#64, Val.int W.w64 sretPtr] ∧
            hayLen < 2 ^ 64 ∧ needlePtr.toNat + 1 ≤ 2 ^ 64⌝ ∗
          ptsTo needlePtr dqNeedle [b] ∗ ptsToUninit sretPtr 104
        ipm enter as [pure hpre, hres]
        rcases hpre with ⟨hsret, hhay, hhayLen, hneed, hneedLen, hhay64, hneedBnd⟩
        ipm goal split left []
        · ipm goal pure; exact ⟨by simp [hsret, hhay, hhayLen, hneed, hneedLen], hhay64, hneedBnd⟩
        · ipm goal exact hres)
      (fun _ _ => by
        dsimp only [coreStrSearcherNewSingleByteSpec, CallSpec.toAbiSpec, CallSpec.sret4, v4Spec]
        exact Entails.refl _)
      hLower ?_
    intro args ab
    have hAlloc : allocaRes strSearcherNew_l2.allocas ab = emp := rfl
    rw [hAlloc, sepConj_emp]
    dsimp only [v4Spec, wpFnTerm]
    have hEnt : strSearcherNew_l2.entry = 0 := rfl
    rw [hEnt]
    apply pure_sepConj_elim_left
    rintro ⟨rfl, hhayLen64, hneedBnd⟩
    -- blk 0..5: needleLen = 1 → call bcmp(needlePtr, needlePtr + 1, 0)
    wp_erased_steps
    rw [show (1#64 == 0#64) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    rw [show (1#64 != 1#64) = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    simp only [BitVec.zero_or]
    rw [show (1#64).ult 0#64 = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    rw [show evalOvfPred .addU .w64 1#64 0#64 = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    rw [show (1#64).ult 1#64 = false by decide]
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    simp only [BitVec.zero_or]
    refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
      (spec := bcmpV4) (F := ptsTo needlePtr dqNeedle [b] ∗ ptsToUninit sretPtr 104)
      ⟨rfl, rfl, rfl⟩ ?_ fun retVals => ?_
    · ipm enter as [hNeedle, hSret]
      ipm goal split left []
      · dsimp only [bcmpV4, envGetList, envGet, List.map_cons, List.map_nil,
          List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
        ipm goal pure; rfl
      · ipm frame!
    dsimp only [bcmpV4]
    refine pure_sepConj_elim_left fun hret => ?_
    rcases hret with ⟨r0, rfl, hr0⟩
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    wp_erased_pure
    rw [show BitVec.truncate W.w32.bits r0 = 0#32 from hr0]
    -- blk 9..22 (load + store 1 at +0x50 via `wp_erased_steps`, then stores 2..13)
    repeat first
      | wp_erased_steps
      | (simp only [beq_self_eq_true, ↓reduceIte])
      | (rw [show (1#64).ule 1#64 = true by decide]; simp only [↓reduceIte])
      | (rw [show (1#64).ult 1#64 = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte])
      | (rw [show (1#64 == 0#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte])
      | (rw [show (1#64 != 1#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte])
      | (rw [show (0#64).ule 1#64 = true by decide]; simp only [↓reduceIte])
      | (rw [show (0#64).ult 1#64 = true by decide]; simp only [↓reduceIte])
      | (rw [show (1#64).ult 0#64 = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte])
      | (rw [show (4#64).ule 1#64 = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte])
      | (rw [show (1#64 == 1#64) = true by decide]; simp only [↓reduceIte])
      | (rw [show (0#64 == 1#64) = false by decide]; simp only [Bool.false_eq_true, ↓reduceIte])
      | (rw [show (1#64 != 0#64) = true by decide]; simp only [↓reduceIte])
      | (rw [show (0#64 != 1#64) = true by decide]; simp only [↓reduceIte])
    have ha18 : sretPtr + 0x18#64 = sretPtr + 0x10#64 + 0x08#64 := by bv_solve
    have ha28 : sretPtr + 0x28#64 = sretPtr + 0x20#64 + 0x08#64 := by bv_solve
    have ha38 : sretPtr + 0x38#64 = sretPtr + 0x30#64 + 0x08#64 := by bv_solve
    have ha48 : sretPtr + 0x48#64 = sretPtr + 0x40#64 + 0x08#64 := by bv_solve
    have ha58 : sretPtr + 0x58#64 = sretPtr + 0x50#64 + 0x08#64 := by bv_solve
    have hSplit80 : ptsToUninit sretPtr 80 =
        (ptsToUninit sretPtr 8 ∗
         ptsToUninit (sretPtr + 0x08#64) 8 ∗
         ptsToUninit (sretPtr + 0x10#64) 8 ∗
         ptsToUninit (sretPtr + 0x10#64 + 0x08#64) 8 ∗
         ptsToUninit (sretPtr + 0x20#64) 8 ∗
         ptsToUninit (sretPtr + 0x20#64 + 0x08#64) 8 ∗
         ptsToUninit (sretPtr + 0x30#64) 8 ∗
         ptsToUninit (sretPtr + 0x30#64 + 0x08#64) 8 ∗
         ptsToUninit (sretPtr + 0x40#64) 8 ∗
         ptsToUninit (sretPtr + 0x40#64 + 0x08#64) 8) := by
      have h1 := ptsToUninit_split sretPtr 8 72 (by omega)
      have h2 := ptsToUninit_split (sretPtr + 8#64) 8 64 (by omega)
      have h3 := ptsToUninit_split (sretPtr + 16#64) 8 56 (by omega)
      have h4 := ptsToUninit_split (sretPtr + 24#64) 8 48 (by omega)
      have h5 := ptsToUninit_split (sretPtr + 32#64) 8 40 (by omega)
      have h6 := ptsToUninit_split (sretPtr + 40#64) 8 32 (by omega)
      have h7 := ptsToUninit_split (sretPtr + 48#64) 8 24 (by omega)
      have h8 := ptsToUninit_split (sretPtr + 56#64) 8 16 (by omega)
      have h9 := ptsToUninit_split (sretPtr + 64#64) 8 8 (by omega)
      have ha1 : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := by bv_solve
      have ha2 : sretPtr + 16#64 + 8#64 = sretPtr + 24#64 := by bv_solve
      have ha3 : sretPtr + 24#64 + 8#64 = sretPtr + 32#64 := by bv_solve
      have ha4 : sretPtr + 32#64 + 8#64 = sretPtr + 40#64 := by bv_solve
      have ha5 : sretPtr + 40#64 + 8#64 = sretPtr + 48#64 := by bv_solve
      have ha6 : sretPtr + 48#64 + 8#64 = sretPtr + 56#64 := by bv_solve
      have ha7 : sretPtr + 56#64 + 8#64 = sretPtr + 64#64 := by bv_solve
      have ha8 : sretPtr + 64#64 + 8#64 = sretPtr + 72#64 := by bv_solve
      rw [h1, h2, ha1, h3, ha2, h4, ha3, h5, ha4, h6, ha5, h7, ha6, h8, ha7, h9, ha8]
    have hSplit16 : ptsToUninit (sretPtr + BitVec.ofNat 64 (80 + 8)) (104 - (80 + 8)) =
        (ptsToUninit (sretPtr + 0x50#64 + 0x08#64) 8 ∗ ptsToUninit (sretPtr + 0x60#64) 8) := by
      have ha : sretPtr + BitVec.ofNat 64 (80 + 8) = sretPtr + 0x50#64 + 0x08#64 := by bv_solve
      have hb : sretPtr + 0x50#64 + 0x08#64 + 8#64 = sretPtr + 0x60#64 := by bv_solve
      rw [ha, show 104 - (80 + 8) = 8 + 8 by decide, ptsToUninit_split _ _ _ (by omega), hb]
    rw [hSplit80, hSplit16]
    refine Entails.trans (by sep_perm :
        _ ⊢ ptsToUninit (sretPtr + 0x50#64 + 0x08#64) 8 ∗
            ptsToUninit (sretPtr + 0x60#64) 8 ∗
            ptsToUninit sretPtr 8 ∗
            ptsToUninit (sretPtr + 0x08#64) 8 ∗
            ptsToUninit (sretPtr + 0x10#64) 8 ∗
            ptsToUninit (sretPtr + 0x10#64 + 0x08#64) 8 ∗
            ptsToUninit (sretPtr + 0x20#64) 8 ∗
            ptsToUninit (sretPtr + 0x20#64 + 0x08#64) 8 ∗
            ptsToUninit (sretPtr + 0x30#64) 8 ∗
            ptsToUninit (sretPtr + 0x30#64 + 0x08#64) 8 ∗
            ptsToUninit (sretPtr + 0x40#64) 8 ∗
            ptsToUninit (sretPtr + 0x40#64 + 0x08#64) 8 ∗
            (ptsTo (sretPtr + 0x50#64) .full (leBytes64 (BitVec.ofNat 64 hayLen)) ∗
             ptsTo needlePtr dqNeedle [b])) ?_
    -- Store 2..13: +0x58, +0x60, +0x00 .. +0x48
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    wp_erased_pure; simp only [sepConj_assoc]
    refine wpOps_store_sret_uninit rfl ?_
    -- Term.ret []
    wp_erased_steps
    refine Entails.trans ?_ (bupd_intro _)
    rw [emp_sepConj]
    simp only [BitVec.zero_or, BitVec.or_zero, shl_zext_w8_eq,
      ← ha18, ← ha28, ← ha38, ← ha48, ← ha58]
    dsimp only [TwoWaySearcherOwn, twoWaySingleByteInit]
    exact Entails.of_eq (by sep_perm)
  exact fnSpecAt_of_abiCallOk hAbiOk

/-- Symbol-level `@[fn_spec]` contract for `core::str::pattern::StrSearcher::new` on any 1-byte needle `[b]`. -/
@[fn_spec "_RNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3new"]
theorem coreStrSearcherNew_single_byte_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sretPtr hayPtr needlePtr : BitVec 64) (dqNeedle : Dfrac) (hayLen : Nat) (b : BitVec 8)
    (hsym : pl.symAddr "_RNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3new" =
      pl.atomAddr rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom pl)
    (hven : ctx ⊢ AtomVeneersLoaded rNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3newAtom pl)
    (hBcmp : ctx ⊢ FnSpecAt onExit (pl.symAddr "bcmp")
      (bcmpCallSpec needlePtr (needlePtr + 1#64) .discarded .discarded [] [])) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvMsu_NtNtCs2kXltWtc1W_4core3str7patternNtB5_11StrSearcher3new")
      (coreStrSearcherNewSingleByteSpec sretPtr hayPtr needlePtr dqNeedle hayLen b) := by
  rw [hsym]
  exact coreStrSearcherNew_single_byte_ok sretPtr hayPtr needlePtr dqNeedle hayLen b hcode hven hBcmp

end VerifiedLibraries.RustStd

end
