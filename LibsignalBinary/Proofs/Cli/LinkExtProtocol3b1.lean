/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Core
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ErrorFmt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkPanicHookBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2
import LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a
import LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1
import GeneratedLean.SpqrAtoms

/-!
# `<spqr::Error as Display>::fmt` Internal Shims & Bucket 0 (`Cli.LinkExtProtocol3b1`)

Provides shared stack/slice lemmas, bounded `Display::fmt` leaf shims (`&u32`, `&u64`,
`&serialize::Error`, `&PolynomialError`, `&EncodingError`), and Bucket-0 direct `write_str`
variants of `<spqr::Error as Display>::fmt` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

public section

namespace LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk CodeAtomLoaded Dfrac Entails MachineRegs RODataAtomLoaded Reaches
  SepPersistent SepProp affine_elim emp emp_sepConj
  length_leBytes32 length_leBytes64 pers_dup ptsTo ptsToU8 ptsToU32 ptsToU64
  ptsTo_append pure_sepConj_intro_left
  roDataAtomLoaded_bounds roDataAtomLoaded_extract_slice
  sepConj_assoc sepConj_elim_left sepConj_emp
  sepConj_mono sepConj_mono_right
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (CodeAtom LinkPlacement ObjDataAtom)
open VerifiedLibraries.RustStd (defaultFmtFlags formatterBytes)
open CryptoVerification.LibsignalSpqrV1 (Error)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PanicHookLoadedCtx PanicHookPlacement)
open LibsignalBinary.Proofs.Spqr.Defs (
  SpqrErrorBytesMatch SpqrErrorOwn reaches_pull_pure_4 spqrErrorTag
)
open LibsignalBinary.Proofs.Spqr.ErrorFmt (
  SpqrErrorFmtCodeCtx SpqrErrorFmtPlacement displayRefU32Atom displayRefU64Atom
  encErrRefFmtAtom litPolyErrPrefix polyErrRefFmtAtom serErrRefFmtAtom
  spqrErrorFmtAtom spqrErrorFmtJtAtom
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookBase (PanicHookExtraCtx PanicHookExtraPlacement)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt2 (
  BoundedFmtVtable bfmtArgSpec bfmtDisplayU64Spec bfmtPadIntegralSpec bfmt_display_u64_ok
  bfmt_formatter_write_str_ok bfmt_pad_integral_sym_ok
)
open LibsignalBinary.Proofs.Cli.LinkPanicHookFmt2 (
  u32DisplayCoreSpec u32DisplayCoreSpec_frameX16 u32DisplayCoreSpec_frameX30
  u32PadCallSpec u32_display_core_ok
)
open LibsignalBinary.Proofs.Cli.LinkExtSpqrFmt4a (bfmt_write1_ok)
open LibsignalBinary.Proofs.Cli.LinkExtProtocol2a1 (reaches_pure_4th)
open LibsignalBinary.Generated.Spqr (
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom
  lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom str1_1_offa31Atom
)

attribute [local simp] bfmtDisplayU64Spec u32DisplayCoreSpec
  u32DisplayCoreSpec_frameX16 u32DisplayCoreSpec_frameX30

/-! ## 1. Context Lifting & Stack / `.rodata` / Slice Helpers -/

@[expose] def liftVt {onExit : ProcessOutcome → Prop} {ctx ctx1 : SepProp}
    (vt : BoundedFmtVtable onExit ctx) (hsub : ctx1 ⊢ ctx) : BoundedFmtVtable onExit ctx1 where
  vtablePtr := vt.vtablePtr
  writeStrFn := vt.writeStrFn
  stackNeed := vt.stackNeed
  recv := vt.recv
  hvtable_bound := vt.hvtable_bound
  hvtable_align := vt.hvtable_align
  hvtable_slot := Entails.trans hsub vt.hvtable_slot
  recv_mono := vt.recv_mono
  hwrite_str := fun dp sp dq bs rem hbs => AbiCallOk.mono_ctx hsub (vt.hwrite_str dp sp dq bs rem hbs)

theorem formatterBytes_read0 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 0 = d := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 0 = d; simp

theorem formatterBytes_read8 (d v : BitVec 64) (fl : BitVec 32) (w p : BitVec 16) :
    word64OfBytesLE (AtomSep.Pure.readSlice (formatterBytes d v fl w p) 0 16) 8 = v := by
  change word64OfBytesLE (leBytes64 d ++ leBytes64 v) 8 = v; simp

attribute [local simp] formatterBytes_read0 formatterBytes_read8

theorem reaches_congr_pc {onExit : ProcessOutcome → Prop} {pc pc' : BitVec 64}
    {state : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc = pc') (hk : Reaches onExit pc' state post) : Reaches onExit pc state post :=
  hpc ▸ hk

theorem roData_ptsTo_full {atom : ObjDataAtom} {pl : LinkPlacement}
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    RODataAtomLoaded atom pl ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes := by
  simpa [List.take_of_length_le (Nat.le_of_eq hlen)] using
    roDataAtomLoaded_extract_slice (atom := atom) (pl := pl) (off := 0) (len := atom.size)
      (by omega) hrel hlen

theorem reaches_with_roData {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {callerAtom : CodeAtom} {atom : ObjDataAtom} {pl : LinkPlacement}
    {ctx state : SepProp} [SepPersistent ctx] {post : BitVec 64 → SepProp}
    (hsplit : state ⊢ state ∗ ctx)
    (hcode : ctx ⊢ CodeAtomLoaded callerAtom pl) (hro : ctx ⊢ RODataAtomLoaded atom pl)
    (hk : let ctx' := ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes
      (ctx' ⊢ ctx) → (ctx' ⊢ CodeAtomLoaded callerAtom pl) →
      (pl.atomAddr atom.id).toNat + atom.bytes.length ≤ 2 ^ 64 →
      Reaches onExit pc (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) post)
    (hrel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by rfl) :
    Reaches onExit pc state post := by
  have hout : ctx ⊢
      (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
        ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) :=
    Entails.trans (Entails.of_eq (pers_dup ctx))
      (sepConj_mono (Entails.trans hro (roDataAtomLoaded_bounds atom pl))
        (Entails.trans hro (roData_ptsTo_full hrel hlen)))
  have hpre : state ⊢
      (⌜(pl.atomAddr atom.id).toNat % Nat.max atom.align 1 = 0 ∧
        (pl.atomAddr atom.id).toNat + atom.size ≤ 2 ^ 48⌝ ∗
        (state ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes)) :=
    Entails.trans hsplit (Entails.trans (sepConj_mono_right state hout) (by sep_perm))
  refine Reaches.mono_pre hpre (Reaches.pure_left fun ⟨_, h48⟩ => ?_)
  have hsub : (ctx ∗ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) ⊢ ctx :=
    sepConj_elim_left _ _
  exact hk hsub (Entails.trans hsub hcode) (by omega)

theorem reaches_pull_exists_4 {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (hk : ∀ x, Reaches onExit pc (A ∗ B ∗ C ∗ (Φ x ∗ rest)) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ((∃ₛ x, Φ x) ∗ rest)) post := by
  rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right, sepExists_sepConj_right]
  exact Reaches.exists_left hk

theorem stack_off_toNat {sp : BitVec 64} {frame off : Nat}
    (hsp : frame ≤ sp.toNat) (hoff : off ≤ frame) (hf : frame < 2 ^ 64) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat = sp.toNat - frame + off := by
  have hlt := sp.isLt
  have h1 : (sp - BitVec.ofNat 64 frame).toNat = sp.toNat - frame := by
    rw [BitVec.toNat_sub_of_le]
    · simp only [BitVec.toNat_ofNat]; omega
    · rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  rw [BitVec.toNat_add, h1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : sp.toNat - frame + off < 2 ^ 64)]

theorem stack_off_bound {sp : BitVec 64} {frame off sz : Nat} (hsp : frame ≤ sp.toNat)
    (hoff : off + sz ≤ frame := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have := sp.isLt; rw [stack_off_toNat hsp (by omega) hf]; omega

theorem stack_off_align8 {sp : BitVec 64} {frame off : Nat} (hal : sp.toNat % 16 = 0)
    (hsp : frame ≤ sp.toNat) (hf8 : frame % 8 = 0 := by decide) (ho8 : off % 8 = 0 := by decide)
    (hoff : off ≤ frame := by decide) (hf : frame < 2 ^ 64 := by decide) :
    (sp - BitVec.ofNat 64 frame + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  rw [stack_off_toNat hsp hoff hf]; omega

theorem self_off_bound {ptr : BitVec 64} {off sz : Nat} (h24 : ptr.toNat + 24 ≤ 2 ^ 64)
    (hoff : off + sz ≤ 24 := by decide) (ho : off < 24 := by decide) :
    (ptr + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem x29_sub16_eq (base : BitVec 64) : base + 64#64 - 16#64 = base + 48#64 := by bv_omega

theorem list_split_extract {bs mid : List (BitVec 8)} {lo len : Nat}
    (hext : bs.extract lo (lo + len) = mid) :
    bs = bs.take lo ++ (mid ++ bs.drop (lo + len)) := by
  have hd : (bs.drop lo).take len = mid := by
    simpa [List.extract_eq_take_drop, Nat.add_sub_cancel_left] using hext
  conv_lhs => rw [← List.take_append_drop lo bs, ← List.take_append_drop len (bs.drop lo)]
  rw [hd, List.drop_drop]

theorem ptsTo_split_extract {ptr : BitVec 64} {dq : Dfrac} {bs mid : List (BitVec 8)}
    (lo len : Nat) (hlen : bs.length = 24) (hlo : lo + len ≤ 24)
    (hext : bs.extract lo (lo + len) = mid) (hmid : mid.length = len) :
    ptsTo ptr dq bs =
      (ptsTo ptr dq (bs.take lo) ∗
        (ptsTo (ptr + BitVec.ofNat 64 lo) dq mid ∗
          ptsTo (ptr + BitVec.ofNat 64 (lo + len)) dq (bs.drop (lo + len)))) := by
  have htl : (bs.take lo).length = lo := by simp [hlen]; omega
  have hdl : (bs.drop (lo + len)).length = 24 - (lo + len) := by simp [hlen]
  conv_lhs => rw [list_split_extract hext]
  rw [ptsTo_append (by rw [htl, List.length_append, hmid, hdl]; omega), htl,
    ptsTo_append (by rw [hmid, hdl]; omega), BitVec.add_assoc, hmid]
  have ha : BitVec.ofNat 64 lo + BitVec.ofNat 64 len = BitVec.ofNat 64 (lo + len) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [ha]

theorem extract1_of_getElem1 {bs : List (BitVec 8)} {sub : BitVec 8}
    (hlen : bs.length = 24) (h1 : bs[1]? = some sub) : bs.extract 1 2 = [sub] := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, tl⟩⟩ <;> simp at hlen h1; subst h1; rfl

theorem extract2_concat {bs m1 m2 : List (BitVec 8)} (lo l1 l2 : Nat)
    (he1 : bs.extract lo (lo + l1) = m1) (he2 : bs.extract (lo + l1) (lo + l1 + l2) = m2) :
    bs.extract lo (lo + l1 + l2) = m1 ++ m2 := by
  rw [List.extract_eq_take_drop, Nat.add_sub_cancel_left] at he1 he2
  rw [List.extract_eq_take_drop, show lo + l1 + l2 - lo = l1 + l2 by omega,
    List.take_add, he1, List.drop_drop, he2]

theorem ptsTo_pair32 (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 32) :
    ptsTo (ptr + 4#64) dq (leBytes32 a ++ leBytes32 b) =
      (ptsToU32 (ptr + 4#64) dq a ∗ ptsToU32 (ptr + 8#64) dq b) := by
  have hp := ptsTo_append (addr := ptr + 4#64) (dq := dq) (bs1 := leBytes32 a) (bs2 := leBytes32 b) (by simp)
  have ha : ptr + 4#64 + BitVec.ofNat 64 4 = ptr + 8#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [ptsToU32]; simpa [ha] using hp

theorem ptsTo_pair64 (ptr : BitVec 64) (dq : Dfrac) (a b : BitVec 64) :
    ptsTo (ptr + 8#64) dq (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (ptr + 8#64) dq a ∗ ptsToU64 (ptr + 16#64) dq b) := by
  have hp := ptsTo_append (addr := ptr + 8#64) (dq := dq) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)
  have ha : ptr + 8#64 + BitVec.ofNat 64 8 = ptr + 16#64 := by rw [BitVec.add_assoc]; rfl
  dsimp only [ptsToU64]; simpa [ha] using hp

theorem reassoc_args2_stack (spBase v0 fn : BitVec 64) :
    (ptsTo (spBase + 8#64) .full (leBytes64 v0 ++ leBytes64 (spBase + 8#64)) ∗
      (ptsTo (spBase + 24#64) .full (leBytes64 fn ++ leBytes64 (spBase + 48#64)) ∗
        ptsTo (spBase + 40#64) .full (leBytes64 fn))) =
    (ptsToU64 (spBase + 8#64) .full v0 ∗ ptsTo (spBase + 16#64) .full
      (leBytes64 (spBase + 8#64) ++ leBytes64 fn ++
        (leBytes64 (spBase + 48#64) ++ leBytes64 fn))) := by
  have h1 := ptsTo_append (addr := spBase + 8#64) (dq := .full) (bs1 := leBytes64 v0)
    (bs2 := leBytes64 (spBase + 8#64)) (by simp)
  have h2 := ptsTo_append (addr := spBase + 24#64) (dq := .full)
    (bs1 := leBytes64 fn ++ leBytes64 (spBase + 48#64)) (bs2 := leBytes64 fn) (by simp)
  have h3 := ptsTo_append (addr := spBase + 16#64) (dq := .full) (bs1 := leBytes64 (spBase + 8#64))
    (bs2 := (leBytes64 fn ++ leBytes64 (spBase + 48#64)) ++ leBytes64 fn) (by simp)
  simp only [length_leBytes64, List.length_append] at h1 h2 h3
  have ha1 : spBase + 8#64 + BitVec.ofNat 64 8 = spBase + 16#64 := by rw [BitVec.add_assoc]; rfl
  have ha2 : spBase + 24#64 + BitVec.ofNat 64 (8 + 8) = spBase + 40#64 := by rw [BitVec.add_assoc]; rfl
  have ha3 : spBase + 16#64 + BitVec.ofNat 64 8 = spBase + 24#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha1] at h1; rw [ha2] at h2; rw [ha3] at h3
  rw [h1, ← h2, sepConj_assoc, ← h3, List.append_assoc, List.append_assoc]; rfl

theorem mk_non_param_err_own {selfPtr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {err : Error}
    (hself24 : selfPtr.toNat + 24 ≤ 2 ^ 64) (hm : SpqrErrorBytesMatch bs err)
    (hnp : match err with | .invalidParams _ => False | _ => True) :
    ptsTo selfPtr dq bs ⊢ SpqrErrorOwn selfPtr dq err := by
  cases err <;> try exact False.elim hnp
  all_goals
    dsimp only [SpqrErrorOwn]; simp only [sepConj_emp]
    refine Entails.trans ?_ (sepExists_intro _ bs)
    exact pure_sepConj_intro_left ⟨hself24, hm⟩ Entails.rfl

@[expose] def nonParamBucket : Error → UInt8
  | .stateDecode | .notImplemented | .msgDecode | .macVerifyFailed | .versionMismatch
  | .minimumVersion | .erroneousDataReceived | .chainNotAvailable => 0
  | .keyTrimmed _ | .keyAlreadyRequested _ | .epochOutOfRange _ | .encodingDecoding
  | .serialization => 1
  | .keyJump _ _ | .sendKeyEpochDecreased _ _ | .invalidParams _ => 2

theorem nat_max_eq (a b : Nat) : Nat.max a b = max a b := rfl

theorem bfmt_err_stk {vtStack argStack : Nat}
    (h : argStack = 32 + Nat.max 160 vtStack ∨ argStack = 80 + Nat.max 160 vtStack ∨
         argStack = 160 + vtStack ∨ argStack = vtStack) :
    112 + Nat.max argStack vtStack ≤ (448 + vtStack) - 80 := by
  rcases h with rfl | rfl | rfl | rfl <;> simp only [nat_max_eq] <;> omega

/-! ## 2. Internal `BoundedFmtVtable` Leaf Shims & Bucket-0 Variants -/

set_option hygiene false in
local macro "with_ro" ctxTerm:term:max hcode:ident hro:ident hsub:ident hcodeP:ident hroBd:ident : tactic =>
  `(tactic| refine reaches_with_roData (by sep_rw [Entails.of_eq (pers_dup $ctxTerm)]; sep_perm)
    $hcode $hro fun $hsub $hcodeP $hroBd => ?_)

theorem display_ref_u32_bfmt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (v : BitVec 32)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (hval4 : valPtr.toNat + 4 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem10 : 10 ≤ rem)
    (hcode : ctx ⊢ CodeAtomLoaded displayRefU32Atom pl)
    (hven : pl.veneerAt displayRefU32Atom.id 0x04 = none)
    (hplPh : PanicHookPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr displayRefU32Atom.id) ctx
      (bfmtArgSpec vt (32 + Nat.max 160 vt.stackNeed) 10
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU32 valPtr vdq v) refPtr fmtPtr dataPtr rem) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1; sym_steps
  have hf1 : defaultFmtFlags &&& 0x200000#32 = 0#32 := by decide
  have hf2 : defaultFmtFlags &&& 0x800000#32 = 0#32 := by decide
  have hcall := u32_display_core_ok valPtr vdq v rb.x1 (Nat.max 160 vt.stackNeed)
    (ptsTo rb.x1 .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      vt.recv dataPtr rem)
    (fun x0 =>
      ptsTo rb.x1 .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ⌜x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - 10))
    hplPh hplEx hctxPh hctxEx
    (fun digitsPtr digits _ hlen => by
      have hpad := bfmt_pad_integral_sym_ok vt rb.x1 dataPtr .full defaultFmtFlags 0#16
        digitsPtr .full digits rem (by omega) hplPh hctxPh
      refine AbiCallOk.conseq
        (spec := bfmtPadIntegralSpec vt rb.x1 dataPtr .full defaultFmtFlags 0#16
          digitsPtr .full digits rem)
        (Nat.le_refl _) (fun _ => ?_) (fun _ rb' => ?_) hpad
      · dsimp only [u32PadCallSpec, bfmtPadIntegralSpec]
        refine AtomSep.pure_sepConj_elim_left fun ⟨h0, h1, h3, h4, h5, hb⟩ => ?_
        exact pure_sepConj_intro_left ⟨h0, h1, h3, h4, h5, hfmtAl, hfmt24, hb, hf1, hf2⟩
          (by sep_perm)
      · dsimp only [u32PadCallSpec, bfmtPadIntegralSpec]
        refine Entails.trans (by sep_perm : _ ⊢ ptsTo digitsPtr .full digits ∗
          ptsTo rb.x1 .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
          ⌜rb'.x0.truncate 32 = 0#32⌝ ∗ vt.recv dataPtr (rem - digits.length)) ?_
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (vt.recv_mono dataPtr (by omega : rem - 10 ≤ rem - digits.length)))))
  sym_call hcall

theorem display_ref_u64_bfmt_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (v : BitVec 64)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (hval8 : valPtr.toNat + 8 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem20 : 20 ≤ rem)
    (hcode : ctx ⊢ CodeAtomLoaded displayRefU64Atom pl)
    (hven : pl.veneerAt displayRefU64Atom.id 0x04 = none)
    (hplPh : PanicHookPlacement pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr displayRefU64Atom.id) ctx
      (bfmtArgSpec vt (80 + Nat.max 160 vt.stackNeed) 20
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU64 valPtr vdq v) refPtr fmtPtr dataPtr rem) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1; sym_steps
  have hcall := bfmt_display_u64_ok vt valPtr vdq v rb.x1 dataPtr .full defaultFmtFlags 0#16
    rem hrem20 hplPh hctxPh
  have hf1 : defaultFmtFlags &&& 0x200000#32 = 0#32 := by decide
  have hf2 : defaultFmtFlags &&& 0x800000#32 = 0#32 := by decide
  sym_call hcall

set_option hygiene false in
local macro "bfmt_ref_ws_tail" roAtom:ident hro:ident bud:term:max : tactic =>
  `(tactic| {
    sym_steps; with_ro ctx hcode $hro hsub hcode' hroBd
    have hlen_le : (ObjDataAtom.bytes $roAtom).length ≤ $bud := by decide
    have hstk_vt : (liftVt vt hsub).stackNeed ≤ vt.stackNeed := Nat.le_refl _
    have hws := bfmt_formatter_write_str_ok (liftVt vt hsub) rb.x1 dataPtr .full
      defaultFmtFlags 0#16 0#16 (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded
      (ObjDataAtom.bytes $roAtom) rem (by omega) hplEx (Entails.trans hsub hctxEx)
    sym_call hws <;> {
      dsimp only [liftVt]
      have hmono := vt.recv_mono dataPtr (r1 := rem - $bud)
        (r2 := rem - (ObjDataAtom.bytes $roAtom).length) (by omega)
      have hdrop : ptsTo (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded
          (ObjDataAtom.bytes $roAtom) ⊢ emp := affine_elim _
      sep_rw [hdrop, hmono]; sep_cancel } })

theorem serialize_error_ref_fmt_bfmt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (hval1 : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem40 : 40 ≤ rem)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr serErrRefFmtAtom.id) ctx
      (bfmtArgSpec vt vt.stackNeed 40 (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub)
        refPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded serErrRefFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro257 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro258 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hven20 := hpl.ven_ser_20; have hven30 := hpl.ven_ser_30
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1; sym_steps; sym_branch hne
  · bfmt_ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_257Atom hro257 40
  · bfmt_ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_258Atom hro258 40

theorem poly_error_ref_fmt_bfmt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (hval1 : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem37 : 37 ≤ rem)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr polyErrRefFmtAtom.id) ctx
      (bfmtArgSpec vt vt.stackNeed 37 (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub)
        refPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded polyErrRefFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro280 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro281 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro282 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hven24 := hpl.ven_poly_24; have hven34 := hpl.ven_poly_34; have hven44 := hpl.ven_poly_44
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1; sym_steps; sym_branch h0
  · bfmt_ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_280Atom hro280 37
  · sym_steps; sym_branch h1
    · bfmt_ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_282Atom hro282 37
    · bfmt_ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_281Atom hro281 37

theorem encoding_error_ref_fmt_bfmt_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (refPtr valPtr : BitVec 64) (rdq vdq : Dfrac) (sub : BitVec 8)
    (fmtPtr dataPtr : BitVec 64) (rem : Nat)
    (href8 : refPtr.toNat + 8 ≤ 2 ^ 64) (hval1 : valPtr.toNat + 1 ≤ 2 ^ 64)
    (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hrem55 : 55 ≤ rem)
    (hpl : SpqrErrorFmtPlacement pl) (hplPh : PanicHookPlacement pl)
    (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxPh : ctx ⊢ PanicHookLoadedCtx pl)
    (hctxEx : ctx ⊢ PanicHookExtraCtx pl) :
    AbiCallOk onExit (pl.atomAddr encErrRefFmtAtom.id) ctx
      (bfmtArgSpec vt (160 + vt.stackNeed) 55
        (ptsToU64 refPtr rdq valPtr ∗ ptsToU8 valPtr vdq sub) refPtr fmtPtr dataPtr rem) := by
  have hcode : ctx ⊢ CodeAtomLoaded encErrRefFmtAtom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro255 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hro256 : ctx ⊢ RODataAtomLoaded lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hroa31 : ctx ⊢ RODataAtomLoaded str1_1_offa31Atom pl :=
    Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
  have hven34 := hpl.ven_enc_34; have hven68 := hpl.ven_enc_68; have hven8c := hpl.ven_enc_8c
  have hstk_ws : vt.stackNeed ≤ 160 + vt.stackNeed := by omega
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1; sym_steps; sym_branch hle2
  · sym_stack_alloc 48; have hsp48 : 48 ≤ rb.sp.toNat := by assumption
    sym_steps
    have harg_al : (rb.sp - 48#64 + 16#64).toNat % 8 = 0 := stack_off_align8 hsp hsp48
    have href_bd : (rb.sp - 48#64 + 8#64).toNat + 8 ≤ 2 ^ 64 := stack_off_bound hsp48
    have ⟨hlit1, hlit2⟩ : 1 ≤ litPolyErrPrefix.length ∧ litPolyErrPrefix.length < 128 := by decide
    have hstk_fw : 112 + Nat.max vt.stackNeed vt.stackNeed ≤ (160 + vt.stackNeed) - 48 := by
      simp only [nat_max_eq]; omega
    have hfw := bfmt_write1_ok vt vt.stackNeed 37
      (ptsToU64 (rb.sp - 48#64 + 8#64) .full valPtr ∗ ptsToU8 valPtr vdq sub)
      str1_1_offa31Atom litPolyErrPrefix dataPtr (rb.sp - 48#64 + 16#64)
      (rb.sp - 48#64 + 8#64) (pl.atomAddr polyErrRefFmtAtom.id) .full rem
      (by change 18 + 37 ≤ rem; omega) rfl rfl (by decide) hroa31 hplPh hctxPh
      (fun fmtPtr0 hfAl hfBd => poly_error_ref_fmt_bfmt_ok vt (rb.sp - 48#64 + 8#64) valPtr
        .full vdq sub fmtPtr0 dataPtr (rem - litPolyErrPrefix.length) href_bd hval1 hfAl hfBd
        (by change 37 ≤ rem - 18; omega) hpl hplEx hctx hctxEx)
    sym_call hfw; sym_steps; sym_stack_free; sym_ret
  · sym_steps; sym_branch hne3
    · bfmt_ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_256Atom hro256 55
    · bfmt_ref_ws_tail lanon_ee2a7c9dd87421076c4efda6f1cccc03_255Atom hro255 55

set_option hygiene false in
local macro "bfmt_err_ws_arm" armOff:term:max roAtom:ident venProj:ident : tactic =>
  `(tactic| {
    dsimp only [spqrErrorTag] at hbs_cons; (conv => arg 3; dsimp only; rw [emp_sepConj])
    have hro : ctx ⊢ RODataAtomLoaded $roAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have hven := hpl.$venProj
    with_ro ctx hcode hjt hsub0 hcode0 hjtBd; rw [hbs_cons]; sym_steps 10; rw [← hbs_cons]
    refine reaches_congr_pc (pc' := pl.atomAddr spqrErrorFmtAtom.id + $armOff)
      (by try rw [BitVec.add_assoc]; rfl) ?_
    with_ro ctx hcode hro hsub hcode' hroBd; sym_steps; sym_stack_free
    have hsubF : (ctx ∗ ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes ∗
        ptsTo (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded (ObjDataAtom.bytes $roAtom)) ⊢ ctx :=
      sepConj_elim_left _ _
    have hcodeF := Entails.trans hsubF hcode
    have hlen_le : (ObjDataAtom.bytes $roAtom).length ≤ 71 := by decide
    have hstk_vt : (liftVt vt hsubF).stackNeed ≤ 448 + vt.stackNeed := by dsimp [liftVt]; omega
    have hws := bfmt_formatter_write_str_ok (liftVt vt hsubF) rb.x1 dataPtr .full
      defaultFmtFlags 0#16 0#16 (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded
      (ObjDataAtom.bytes $roAtom) rem (by omega) hplEx (Entails.trans hsubF hctxEx)
    sym_call hws; dsimp only [liftVt]
    have hmono := vt.recv_mono dataPtr (r1 := rem - 71)
      (r2 := rem - (ObjDataAtom.bytes $roAtom).length) (by omega)
    have herr := mk_non_param_err_own (dq := dq) hself24 hm trivial
    (try sep_rw [affine_elim (ptsTo (pl.atomAddr spqrErrorFmtJtAtom.id) .discarded spqrErrorFmtJtAtom.bytes)])
    sep_rw [affine_elim (ptsTo (pl.atomAddr (ObjDataAtom.id $roAtom)) .discarded (ObjDataAtom.bytes $roAtom)),
      hmono, herr] <;> try sep_cancel })

set_option hygiene false in
local macro "bfmt_err_preamble" : tactic =>
  `(tactic| (
    have hcode : ctx ⊢ CodeAtomLoaded spqrErrorFmtAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have hjt : ctx ⊢ RODataAtomLoaded spqrErrorFmtJtAtom pl :=
      Entails.trans hctx (by unfold SpqrErrorFmtCodeCtx; sep_cancel)
    have hstk_80 : 80 ≤ 448 + vt.stackNeed := by omega
    apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [bfmtArgSpec]
    conv => arg 3; dsimp only [SpqrErrorOwn]
    refine reaches_pure_4th fun ⟨hx0, hx1⟩ => ?_; subst hx0 hx1
    refine reaches_pull_exists_4 fun bs => ?_; rw [sepConj_assoc]
    refine reaches_pull_pure_4 fun ⟨hself24, hm⟩ => ?_
    have hlen24 : bs.length = 24 := hm.1; have htag0 : bs[0]? = some (spqrErrorTag err) := hm.2.1
    have hbs_cons : bs = spqrErrorTag err :: bs.drop 1 := by
      rcases bs with _ | ⟨b0, tl⟩ <;> simp at hlen24 htag0; subst htag0; rfl
    sym_stack_alloc 80 ))

private theorem bfmt_spqr_error_0_hi {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hrem : 71 ≤ rem) (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (hb : err = .versionMismatch ∨ err = .minimumVersion ∨ err = .erroneousDataReceived ∨
      err = .chainNotAvailable) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  bfmt_err_preamble
  rcases hb with rfl | rfl | rfl | rfl
  · bfmt_err_ws_arm 0x1b8#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_354Atom ven_err_1d4
  · bfmt_err_ws_arm 0x2e8#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_355Atom ven_err_304
  · bfmt_err_ws_arm 0xf0#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_359Atom ven_err_10c
  · bfmt_err_ws_arm 0x178#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_362Atom ven_err_194

theorem bfmt_spqr_error_0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (vt : BoundedFmtVtable onExit ctx)
    (selfPtr fmtPtr dataPtr : BitVec 64) (dq : Dfrac) (err : Error) (rem : Nat)
    (hrem : 71 ≤ rem) (hfmtAl : fmtPtr.toNat % 8 = 0) (hfmt24 : fmtPtr.toNat + 24 ≤ 2 ^ 64)
    (hpl : SpqrErrorFmtPlacement pl) (hplEx : PanicHookExtraPlacement pl)
    (hctx : ctx ⊢ SpqrErrorFmtCodeCtx pl) (hctxEx : ctx ⊢ PanicHookExtraCtx pl)
    (hb : nonParamBucket err = 0) :
    AbiCallOk onExit (pl.atomAddr spqrErrorFmtAtom.id) ctx
      (bfmtArgSpec vt (448 + vt.stackNeed) 71 (SpqrErrorOwn selfPtr dq err)
        selfPtr fmtPtr dataPtr rem) := by
  have hsplit : (err = .stateDecode ∨ err = .notImplemented ∨ err = .msgDecode ∨
      err = .macVerifyFailed) ∨ (err = .versionMismatch ∨ err = .minimumVersion ∨
      err = .erroneousDataReceived ∨ err = .chainNotAvailable) := by
    cases err <;> first
      | exact Or.inl (Or.inl rfl) | exact Or.inl (Or.inr (Or.inl rfl))
      | exact Or.inl (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      | cases hb
  rcases hsplit with hlo | hhi
  · bfmt_err_preamble
    rcases hlo with rfl | rfl | rfl | rfl
    · bfmt_err_ws_arm 0x28#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_347Atom ven_err_44
    · bfmt_err_ws_arm 0x1d8#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_348Atom ven_err_1f4
    · bfmt_err_ws_arm 0x158#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_349Atom ven_err_174
    · bfmt_err_ws_arm 0x198#64 lanon_ee2a7c9dd87421076c4efda6f1cccc03_350Atom ven_err_1b4
  · exact bfmt_spqr_error_0_hi vt selfPtr fmtPtr dataPtr dq err rem hrem hfmtAl hfmt24 hpl hplEx hctx hctxEx hhi

end LibsignalBinary.Proofs.Cli.LinkExtProtocol3b1
