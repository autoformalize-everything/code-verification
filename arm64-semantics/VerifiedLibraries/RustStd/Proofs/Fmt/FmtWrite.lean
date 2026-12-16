/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.RustStd.Proofs.Fmt.DisplayUsize

import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Fmt.FmtWriteV4

/-!
# `core::fmt::write` (`VerifiedLibraries.RustStd.Proofs.Fmt.FmtWrite`)

Verifies `rNvNtCs2kXltWtc1W_4core3fmt5writeAtom` (`@[fn_spec "_RNvNtCs2kXltWtc1W_4core3fmt5write"]`)
on the single-argument newline format template `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`
(`"{}\n"`): constructs a default unpadded `Formatter` (`flags = 0x60000020#32`, `width = 0#16`,
`prec = 0#16`) in its 24-byte stack alloca, invokes the argument formatter callback `(valPtr, fmtFn)`
from `argsPtr`, and if that succeeds, writes the trailing `"\n"` (`[0x0a#8]`) via `vt.writeStrFn`.

Exports both the general callback contract (`fmtWriteSpec`, `fmt_write_atom_ok`, `fmt_write_sym_ok`)
and the ready-made `u64` instantiation (`fmt_write_u64_sym_ok`) composing `display_u64_sym_ok`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

public section

/-! ## Single-Argument `"{}\n"` Callback & Relational Contract -/

/-- Default `Formatter.flags` constructed by `core::fmt::write` for unformatted `{}` (`0x60000020#32`). -/
abbrev defaultFmtFlags : BitVec 32 := 0x60000020#32

/-- Single-argument formatting + trailing newline (`[0x0a#8]`) state-transition relation for
    `core::fmt::write` on template `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`. -/
@[expose] def FmtWriteOneLineRel {σ : Type} (onWrite : σ → List (BitVec 8) → σ → Bool → Prop)
    (argBytes : List (BitVec 8)) (s s_out : σ) (failed : Bool) : Prop :=
  (failed = true ∧ onWrite s argBytes s_out true) ∨
  ∃ s_mid : σ, onWrite s argBytes s_mid false ∧ onWrite s_mid [0x0a#8] s_out failed

/-- AAPCS64 callback contract for a single `core::fmt::Arguments` formatter function `fmtFn(valPtr, fmtPtr)`
    invoked by `core::fmt::write` with a freshly initialized default `Formatter` at `fmtPtr`. -/
@[expose] def fmtArgSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (valPtr fmtPtr dataPtr : BitVec 64) (s : σ) : AbiSpec where
  stackNeed := argStackNeed
  pre := fun rb =>
    ⌜rb.x0 = valPtr ∧ rb.x1 = fmtPtr⌝ ∗ argRes ∗
    ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    vt.recv dataPtr s false
  post := fun _ rb' =>
    argRes ∗ ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜vt.onWrite s argBytes s' failed ∧ rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
      vt.recv dataPtr s' failed

#derive_abi_frames fmtArgSpec

/-- AAPCS64 specification for `core::fmt::write(dataPtr, vt.vtablePtr, templatePtr, argsPtr)`
    on the single-argument newline template `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`. -/
@[expose] def fmtWriteSpec {onExit : ProcessOutcome → Prop} {ctx : SepProp} {σ : Type}
    (vt : FmtWriteVtable onExit ctx σ) (argStackNeed : Nat) (argRes : SepProp)
    (argBytes : List (BitVec 8)) (dataPtr templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ) : AbiSpec where
  stackNeed := 112 + Nat.max argStackNeed vt.stackNeed
  pre := fun rb =>
    ⌜rb.x0 = dataPtr ∧ rb.x1 = vt.vtablePtr ∧ rb.x2 = templatePtr ∧ rb.x3 = argsPtr ∧
      templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false
  post := fun _ rb' =>
    ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
    ∃ₛ failed : Bool, ∃ₛ s' : σ,
      ⌜FmtWriteOneLineRel vt.onWrite argBytes s s' failed ∧
        rb'.x0.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗ vt.recv dataPtr s' failed

#derive_abi_frames fmtWriteSpec

end

/-! ## Private Bitwise, Spatial, and Shallow V4 Helpers -/

open ProofLib.V4 ProofLib.V4.Tactics ProofLib.V4.Shallow ProofLib.Arm64.V4
  ProofLib.Arm64.V4.Bridges

private theorem args_and_one_zero {p : BitVec 64} (h : p.toNat % 8 = 0) :
    ((p &&& 1#64) != 0#64) = false := by
  have h1 : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    rw [Nat.and_one_is_mod]
    omega
  rw [h1]; rfl

private theorem bit0_and_ne_zero_of_trunc32 {x : BitVec 64} {b : Bool}
    (h : x.truncate 32 = if b then 1#32 else 0#32) :
    ((x &&& 1#64) != 0#64) = b := by
  have hbit : (x &&& 1#64) = BitVec.zeroExtend 64 (x.truncate 32 &&& 1#32) := by bv_solve
  rw [hbit, h]
  cases b <;> decide

private theorem ptsTo_split4_template (t : BitVec 64) (dq : Dfrac) :
    ptsTo t dq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo t dq [0xc0#8] ∗ ptsTo (t + 1#64) dq [0x01#8] ∗
       ptsTo (t + 2#64) dq [0x0a#8] ∗ ptsTo (t + 3#64) dq [0x00#8]) := by
  have h1 : ptsTo t dq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo t dq [0xc0#8] ∗ ptsTo (t + 1#64) dq [0x01#8, 0x0a#8, 0x00#8]) :=
    ptsTo_append (addr := t) (dq := dq) (bs1 := [0xc0#8]) (bs2 := [0x01#8, 0x0a#8, 0x00#8]) (by decide)
  have h2 : ptsTo (t + 1#64) dq [0x01#8, 0x0a#8, 0x00#8] =
      (ptsTo (t + 1#64) dq [0x01#8] ∗ ptsTo (t + 2#64) dq [0x0a#8, 0x00#8]) := by
    have h := ptsTo_append (addr := t + 1#64) (dq := dq) (bs1 := [0x01#8]) (bs2 := [0x0a#8, 0x00#8]) (by decide)
    dsimp only [List.length_cons, List.length_nil] at h; rwa [BitVec.add_assoc t 1#64 1#64] at h
  have h3 : ptsTo (t + 2#64) dq [0x0a#8, 0x00#8] =
      (ptsTo (t + 2#64) dq [0x0a#8] ∗ ptsTo (t + 3#64) dq [0x00#8]) := by
    have h := ptsTo_append (addr := t + 2#64) (dq := dq) (bs1 := [0x0a#8]) (bs2 := [0x00#8]) (by decide)
    dsimp only [List.length_cons, List.length_nil] at h; rwa [BitVec.add_assoc t 2#64 1#64] at h
  rw [h1, h2, h3]

private theorem ptsTo_args_pair (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) :
    ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) =
      (ptsTo argsPtr adq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) adq (leBytes64 fmtFn)) := by
  have h := ptsTo_append (addr := argsPtr) (dq := adq) (bs1 := leBytes64 valPtr)
    (bs2 := leBytes64 fmtFn) (by simp [leBytes64])
  simpa [leBytes64] using h

private theorem ptsToUninit_split24 (base : BitVec 64) :
    ptsToUninit base 24 =
      (ptsToUninit base 8 ∗ ptsToUninit (base + 8#64) 8 ∗ ptsToUninit (base + 16#64) 8) := by
  have h1 := ptsToUninit_add (addr := base) (m := 8) (n := 16) (by decide)
  have h2 := ptsToUninit_add (addr := base + 8#64) (m := 8) (n := 8) (by decide)
  have ha : base + 8#64 + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  rw [ha] at h2
  rw [show (24 : Nat) = 8 + 16 from rfl, h1, show (16 : Nat) = 8 + 8 from rfl, h2]

private theorem merge_formatter_3words (base dataPtr vtPtr : BitVec 64) :
    (ptsTo base .full (leBytes64 dataPtr) ∗
      ptsTo (base + 8#64) .full (leBytes64 vtPtr) ∗
      ptsTo (base + 16#64) .full (leBytes64 0x60000020#64)) =
    ptsTo base .full (formatterBytes dataPtr vtPtr defaultFmtFlags 0#16 0#16) := by
  have htail : leBytes64 0x60000020#64 =
      leBytes32 defaultFmtFlags ++ (leBytes16 0#16 ++ leBytes16 0#16) := by decide
  have h2 := ptsTo_append (addr := base + 8#64) (dq := .full) (bs1 := leBytes64 vtPtr)
    (bs2 := leBytes64 0x60000020#64) (by simp [leBytes64])
  have h1 := ptsTo_append (addr := base) (dq := .full) (bs1 := leBytes64 dataPtr)
    (bs2 := leBytes64 vtPtr ++ leBytes64 0x60000020#64) (by simp [leBytes64])
  have ha1 : base + BitVec.ofNat 64 (leBytes64 dataPtr).length = base + 8#64 := by simp [leBytes64]
  have ha2 : base + 8#64 + BitVec.ofNat 64 (leBytes64 vtPtr).length = base + 16#64 := by
    simp [leBytes64, BitVec.add_assoc]
  rw [ha1] at h1; rw [ha2] at h2
  rw [← h2, ← h1, htail]; rfl

private theorem reclaim_formatter_alloca (base dataPtr vtPtr : BitVec 64) :
    ptsTo base .full (formatterBytes dataPtr vtPtr defaultFmtFlags 0#16 0#16) ⊢
      |==> ptsToUninit base 24 :=
  stackFrame_ptsTo_to_uninit_len (by simp [formatterBytes, leBytes64, leBytes32, leBytes16])

private theorem wpOps_store_uninit_arm64
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {a : BitVec 64} {F : SepProp}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : (ptsTo a .full (Val.encodeLE w (envGet env valVar)) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (ptsToUninit a w.bytes ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k :=
  wpOps_store_uninit_erased (A := arm64V4Arch) hAddr hCont

private def fmtWriteMem (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (vtablePtr writeStrFn : BitVec 64) :
    MemState :=
  memState4
    { kind := .immut tdq, ext := { base := templatePtr, len := 4 } }
    [0xc0#8, 0x01#8, 0x0a#8, 0x00#8]
    { kind := .immut adq, ext := { base := argsPtr, len := 8 } }
    (leBytes64 valPtr)
    { kind := .immut adq, ext := { base := argsPtr + 8#64, len := 8 } }
    (leBytes64 fmtFn)
    { kind := .immut .discarded, ext := { base := vtablePtr + 24#64, len := 8 } }
    (leBytes64 writeStrFn)

private theorem fmtWriteMem_wellSized (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (vtablePtr writeStrFn : BitVec 64) :
    (fmtWriteMem templatePtr tdq argsPtr valPtr fmtFn adq vtablePtr writeStrFn).WellSized := by
  refine memStateOfEntries_wellSized _ fun i o bs h => ?_
  match i with
  | 0 => simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | 1 => simp at h; obtain ⟨rfl, rfl⟩ := h; simp [leBytes64]
  | 2 => simp at h; obtain ⟨rfl, rfl⟩ := h; simp [leBytes64]
  | 3 => simp at h; obtain ⟨rfl, rfl⟩ := h; simp [leBytes64]
  | _ + 4 => simp at h

private theorem fmtWriteMem_interp (templatePtr : BitVec 64) (tdq : Dfrac)
    (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (vtablePtr writeStrFn : BitVec 64) :
    Shallow.interp (L := arm64V4Arch.logic)
      (fmtWriteMem templatePtr tdq argsPtr valPtr fmtFn adq vtablePtr writeStrFn) =
      (ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
        ptsTo argsPtr adq (leBytes64 valPtr) ∗
        ptsTo (argsPtr + 8#64) adq (leBytes64 fmtFn) ∗
        ptsTo (vtablePtr + 24#64) .discarded (leBytes64 writeStrFn) ∗ emp) := rfl

public section

/-- Atom-level verification of `core::fmt::write` on `[0xc0#8, 0x01#8, 0x0a#8, 0x00#8]`. -/
theorem fmt_write_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id) ctx
      (fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  let argV4Spec (fmtPtr : BitVec 64) : V4CallSpec SepProp := {
    cc := ccId_gpr 2 1
    pre := fun args =>
      ⌜args = [.int .w64 valPtr, .int .w64 fmtPtr] ∧
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64⌝ ∗
      argRes ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      vt.recv dataPtr s false
    post := fun _ rets =>
      argRes ∗
      ptsTo fmtPtr .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16) ∗
      ∃ₛ failed1 : Bool, ∃ₛ s1 : σ,
        ⌜vt.onWrite s argBytes s1 failed1 ∧
          ∃ rv : BitVec 64, rets = [.int .w64 rv] ∧
            rv.truncate 32 = (if failed1 then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s1 failed1
  }
  let writeNlV4Spec (s1 : σ) : V4CallSpec SepProp := {
    cc := ccId_gpr 3 1
    pre := fun args =>
      ⌜args = [.int .w64 dataPtr, .int .w64 (templatePtr + 2#64), .int .w64 1#64] ∧
        (templatePtr + 2#64).toNat + 1 ≤ 2 ^ 64⌝ ∗
      ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
      vt.recv dataPtr s1 false
    post := fun _ rets =>
      ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗
      ∃ₛ failed2 : Bool, ∃ₛ s2 : σ,
        ⌜vt.onWrite s1 [0x0a#8] s2 failed2 ∧
          ∃ rv : BitVec 64, rets = [.int .w64 rv] ∧
            rv.truncate 32 = (if failed2 then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s2 failed2
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun _ => 0#64
    calls := fun _ _ _ => False
    callsInd := fun fnPtr cc spec =>
      (fnPtr = fmtFn ∧ cc = ccId_gpr 2 1 ∧ ∃ fmtPtr,
        fmtPtr.toNat % 8 = 0 ∧ fmtPtr.toNat + 24 ≤ 2 ^ 64 ∧ spec = argV4Spec fmtPtr) ∨
      (fnPtr = vt.writeStrFn ∧ cc = ccId_gpr 3 1 ∧ ∃ s1, spec = writeNlV4Spec s1)
  }
  have hLower := fmtWrite_lower_l2 (onExit := onExit) pl ctx envCtx argStackNeed vt.stackNeed hcode
    (fun sig fnPtr spec hSig hCall => by
      rcases hCall with ⟨rfl, _, fmtPtr, hfa, hfb, rfl⟩ | ⟨_, hcc, _⟩
      · exact fnSpecAt_of_abiCallOk_v4 (cc := cc2_1) (stackNeed := argStackNeed) hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [argV4Spec, fmtArgSpec, readCallConvArgs, cc2_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_left _ (pure_elim fun ⟨heq, _, _⟩ => ?_)
            injection heq with h0 hrest
            injection hrest with h1 _
            injection h0 with _ h0; injection h1 with _ h1
            exact pure_intro ⟨h0, h1⟩)
          (fun rb rb' => by
            dsimp only [argV4Spec, fmtArgSpec, readCallConvRets, cc2_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
            refine sepExists_elim fun failed1 => sepExists_elim fun s1 => ?_
            refine Entails.trans ?_ (sepExists_intro _ failed1)
            refine Entails.trans ?_ (sepExists_intro _ s1)
            refine sepConj_mono_left _ (pure_elim fun ⟨hw, hr⟩ => pure_intro ?_)
            exact ⟨hw, rb'.x0, rfl, hr⟩)
          (hfmt_fn fmtPtr hfa hfb)
      · simp [ccId_gpr] at hcc)
    (fun sig fnPtr spec hSig hCall => by
      rcases hCall with ⟨_, hcc, _⟩ | ⟨rfl, _, s1, rfl⟩
      · simp [ccId_gpr] at hcc
      · exact fnSpecAt_of_abiCallOk_v4 (cc := cc3_1) (stackNeed := vt.stackNeed) hSig (Nat.le_refl _)
          (fun rb => by
            dsimp only [writeNlV4Spec, fmtWriteStrSpec, readCallConvArgs, cc3_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_left _ (pure_elim fun ⟨heq, hbnd⟩ => ?_)
            injection heq with h0 hrest
            injection hrest with h1 hrest2
            injection hrest2 with h2 _
            injection h0 with _ h0; injection h1 with _ h1; injection h2 with _ h2
            exact pure_intro ⟨h0, h1, h2, hbnd⟩)
          (fun rb rb' => by
            dsimp only [writeNlV4Spec, fmtWriteStrSpec, readCallConvRets, cc3_1, aapcs64CallConv,
              List.map, Arm64Loc.readMachineRegs]
            refine sepConj_mono_right _ ?_
            refine sepExists_elim fun failed2 => sepExists_elim fun s2 => ?_
            refine Entails.trans ?_ (sepExists_intro _ failed2)
            refine Entails.trans ?_ (sepExists_intro _ s2)
            refine sepConj_mono_left _ (pure_elim fun ⟨hw, hr⟩ => pure_intro ?_)
            exact ⟨hw, rb'.x0, rfl, hr⟩)
          (vt.hwrite_str dataPtr (templatePtr + 2#64) tdq [0x0a#8] s1))
  let abiSpec := fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s
  let v4Spec : V4CallSpec SepProp := {
    cc := ccId_gpr 4 1
    pre := fun args =>
      ctx ∗
      ⌜args = [.int .w64 dataPtr, .int .w64 vt.vtablePtr, .int .w64 templatePtr, .int .w64 argsPtr] ∧
        templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
      ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
      ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗ vt.recv dataPtr s false
    post := fun _ rets =>
      ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
      ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗ argRes ∗
      ∃ₛ failed : Bool, ∃ₛ s' : σ,
        ⌜FmtWriteOneLineRel vt.onWrite argBytes s s' failed ∧
          (rets.getD 0 (.int .w64 0#64)).as64.truncate 32 = (if failed then 1#32 else 0#32)⌝ ∗
        vt.recv dataPtr s' failed
  }
  let abiSpecCtx : AbiSpec := {
    stackNeed := abiSpec.stackNeed
    pre := fun rb => ctx ∗ abiSpec.pre rb
    post := abiSpec.post
  }
  have hokCtx : AbiCallOk onExit
      (pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id) ctx abiSpecCtx := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidrMod16_conseq (v4Spec := v4Spec)
      (hStack := Nat.le_refl _)
      (hPre := fun rb => by
        dsimp only [abiSpecCtx, abiSpec, fmtWriteSpec, v4Spec, readCallConvArgs, cc4_1,
          aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
        refine sepConj_mono_right _ (sepConj_mono_left _ (pure_elim fun ⟨h0, h1, h2, h3, htb, ha⟩ =>
          pure_intro ⟨by
            change [Val.int .w64 rb.x0, Val.int .w64 rb.x1, Val.int .w64 rb.x2, Val.int .w64 rb.x3] = _
            rw [h0, h1, h2, h3], htb, ha⟩)))
      (hPost := fun _ rb' => by
        dsimp only [abiSpecCtx, abiSpec, fmtWriteSpec, v4Spec, readCallConvRets, cc4_1,
          aapcs64CallConv, List.map, Arm64Loc.readMachineRegs]
        exact Entails.refl _)
      hLower ?_
    intro args ab hMod16
    have hab_al : (ab 0).toNat % 8 = 0 := by have h := hMod16 0; simp at h; omega
    dsimp only [v4Spec]
    have hAll : allocaRes fmtWrite_l2.allocas ab =
        (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24) := by
      dsimp only [allocaRes, allocaResAux, fmtWrite_l2]
      rw [sepConj_emp]
    rw [hAll]
    refine Entails.trans (by sep_perm : _ ⊢
        ⌜args = [.int .w64 dataPtr, .int .w64 vt.vtablePtr, .int .w64 templatePtr, .int .w64 argsPtr] ∧
          templatePtr.toNat + 4 ≤ 2 ^ 64 ∧ argsPtr.toNat % 8 = 0⌝ ∗
        ⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗
        (ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
          ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
          argRes ∗ vt.recv dataPtr s false ∗ ptsToUninit (ab 0) 24 ∗ ctx)) ?_
    refine pure_sepConj_elim_left ?_; rintro ⟨rfl, htpl_bnd, hargs_al⟩
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    have htpl_split := ptsTo_split4_template templatePtr tdq
    have hargs_split := ptsTo_args_pair argsPtr valPtr fmtFn adq
    have hab_split := ptsToUninit_split24 (ab 0)
    have hfmt_merge := merge_formatter_3words (ab 0) dataPtr vt.vtablePtr
    have hnl_bnd : (templatePtr + 2#64).toNat + 1 ≤ 2 ^ 64 := by
      have ha : (templatePtr + 2#64).toNat = templatePtr.toNat + 2 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change templatePtr.toNat + 2 < 2 ^ 64; omega)]; rfl
      omega
    have hargs0_nw : argsPtr.toNat + 8 ≤ 2 ^ 64 := by have := argsPtr.isLt; omega
    have hargs1_nw : (argsPtr + 8#64).toNat + 8 ≤ 2 ^ 64 := by
      have hmod : (argsPtr + 8#64).toNat % 8 = 0 := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        omega
      have := (argsPtr + 8#64).isLt; omega
    have hws_nw : (vt.vtablePtr + 24#64).toNat + 8 ≤ 2 ^ 64 := by
      have hb := vt.hvtable_bound
      have ha : (vt.vtablePtr + 24#64).toNat = vt.vtablePtr.toNat + 24 := by
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change vt.vtablePtr.toNat + 24 < 2 ^ 64; omega)]; rfl
      omega
    rw [hargs_split, hab_split]
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_mono_right _ vt.hvtable_slot))))) ?_
    let mem0 := fmtWriteMem templatePtr tdq argsPtr valPtr fmtFn adq vt.vtablePtr vt.writeStrFn
    have hWs0 : mem0.WellSized :=
      fmtWriteMem_wellSized templatePtr tdq argsPtr valPtr fmtFn adq vt.vtablePtr vt.writeStrFn
    have hLoadTpl0 : mem0.loadVal .w8 ⟨0, 0, 1⟩ = .int .w8 0xc0#8 := by
      refine loadVal_w8_eq ?_; rfl
    have hLoadTpl1 : mem0.loadVal .w8 ⟨0, 1, 1⟩ = .int .w8 0x01#8 := by
      refine loadVal_w8_eq ?_; rfl
    have hLoadVal : mem0.loadVal .w64 ⟨1, 0, 8⟩ = .int .w64 valPtr := by
      refine loadVal_w64_eq ?_
      simp [mem0, fmtWriteMem, memState4, memStateOfEntries, MemState.readSlice, leBytes64]
    have hLoadFn : mem0.loadVal .w64 ⟨2, 0, 8⟩ = .int .w64 fmtFn := by
      refine loadVal_w64_eq ?_
      simp [mem0, fmtWriteMem, memState4, memStateOfEntries, MemState.readSlice, leBytes64]
    have hLoadWs : mem0.loadVal .w64 ⟨3, 0, 8⟩ = .int .w64 vt.writeStrFn := by
      refine loadVal_w64_eq ?_
      simp [mem0, fmtWriteMem, memState4, memStateOfEntries, MemState.readSlice, leBytes64]
    let u0 := ptsToUninit (ab 0) 8
    let u1 := ptsToUninit (ab 0 + 8#64) 8
    let u2 := ptsToUninit (ab 0 + 16#64) 8
    let fm := ptsTo (ab 0) .full (formatterBytes dataPtr vt.vtablePtr defaultFmtFlags 0#16 0#16)
    let world0 : WorldState SepProp :=
      { mem := mem0
        user := argRes ∗ vt.recv dataPtr s false ∗ u0 ∗ u1 ∗ u2 }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world0 ∗ emp)
      (by
        change _ ⊢ (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
          (argRes ∗ vt.recv dataPtr s false ∗ u0 ∗ u1 ∗ u2)) ∗ emp
        rw [fmtWriteMem_interp]
        dsimp only [u0, u1, u2]
        sep_perm) ?_
    -- Block 0 -> condBr false -> Block 1
    wp_erased_steps
    simp only [BitVec.zero_or, args_and_one_zero hargs_al, Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    -- Block 1: load 0xc0#8 from templatePtr -> != 0 -> Block 2
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
      (oid := 0) (off := 0) rfl htpl_bnd hWs0 (by simp) (by change 0 + 1 ≤ 4; decide) ?_
    rw [hLoadTpl0]
    wp_erased_steps
    simp only [show (BitVec.zeroExtend 32 (192#8 : BitVec 8) == 0#32) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    -- Block 2: load vt.writeStrFn from vt.vtablePtr + 24 -> Blocks 6, 9, 10, 3
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world0)
      (oid := 3) (off := 0) rfl hws_nw hWs0 (by simp) (by change 0 + 8 ≤ 8; decide) ?_
    rw [hLoadWs]
    wp_erased_steps
    rw [show BitVec.zeroExtend 64 (bvInsertBits 16 16 32#32 24576#32) = 0x60000020#64 from rfl,
        show BitVec.zeroExtend 64 (192#8 : BitVec 8) = 192#64 from rfl]
    wp_erased_steps
    simp only [show ((192#64 &&& 128#64) != 0#64) = true from rfl, ↓reduceIte]
    wp_erased_steps
    simp only [show (BitVec.truncate 32 192#64 == 128#32) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]
    wp_erased_steps
    simp only [show (BitVec.truncate 32 192#64 == 192#32) = true from rfl, ↓reduceIte]
    wp_erased_steps
    -- Block 3: store vtPtr at ab 0 + 8, 0x60000020#64 at ab 0 + 16, dataPtr at ab 0
    refine Entails.trans (Q := ptsToUninit (ab 0 + 8#64) 8 ∗
        (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ argRes ∗ vt.recv dataPtr s false ∗ u0 ∗ u2))
      (by
        change (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
          (argRes ∗ vt.recv dataPtr s false ∗ u0 ∗ u1 ∗ u2)) ∗ emp ⊢ _
        dsimp only [u1]; sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w64) (a := ab 0 + 8#64) ?_ ?_
    · rfl
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (ab 0 + 16#64) 8 ∗
        (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ argRes ∗ vt.recv dataPtr s false ∗ u0 ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr)))
      (by
        have hEnc : Val.encodeLE .w64 (.int .w64 vt.vtablePtr) = leBytes64 vt.vtablePtr := rfl
        change (ptsTo (ab 0 + 8#64) .full (Val.encodeLE .w64 (.int .w64 vt.vtablePtr)) ∗ _) ⊢ _
        rw [hEnc]; dsimp only [u2]; sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w64) (a := ab 0 + 16#64) ?_ ?_
    · change (ab 0 + 8#64) + 8#64 = ab 0 + 16#64
      rw [BitVec.add_assoc]; rfl
    wp_erased_steps
    refine Entails.trans (Q := ptsToUninit (ab 0) 8 ∗
        (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ argRes ∗ vt.recv dataPtr s false ∗
          ptsTo (ab 0 + 8#64) .full (leBytes64 vt.vtablePtr) ∗
          ptsTo (ab 0 + 16#64) .full (leBytes64 0x60000020#64)))
      (by
        have hEnc : Val.encodeLE .w64 (.int .w64 0x60000020#64) = leBytes64 0x60000020#64 := rfl
        change (ptsTo (ab 0 + 16#64) .full (Val.encodeLE .w64 (.int .w64 0x60000020#64)) ∗ _) ⊢ _
        rw [hEnc]; dsimp only [u0]; sep_perm) ?_
    refine wpOps_store_uninit_arm64 (w := .w64) (a := ab 0) ?_ ?_
    · rfl
    -- Merge 3 words into `fm` and repack into `world1`
    let world1 : WorldState SepProp :=
      { mem := mem0
        user := argRes ∗ fm ∗ vt.recv dataPtr s false }
    refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world1 ∗ emp)
      (by
        have hEnc : Val.encodeLE .w64 (.int .w64 dataPtr) = leBytes64 dataPtr := rfl
        change (ptsTo (ab 0) .full (Val.encodeLE .w64 (.int .w64 dataPtr)) ∗ _) ⊢
          (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ (argRes ∗ fm ∗ vt.recv dataPtr s false)) ∗ emp
        rw [hEnc]
        dsimp only [fm]
        rw [← hfmt_merge]
        sep_perm) ?_
    -- Load valPtr from argsPtr
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
      (oid := 1) (off := 0) rfl hargs0_nw hWs0
      (by change (argsPtr + (0#64 <<< 4)) = argsPtr + BitVec.ofNat 64 0; simp)
      (by change 0 + 8 ≤ 8; decide) ?_
    rw [hLoadVal]
    wp_erased_steps
    -- Load fmtFn from argsPtr + 8
    refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world1)
      (oid := 2) (off := 0) rfl hargs1_nw hWs0
      (by change ((argsPtr + (0#64 <<< 4)) + 8#64) = (argsPtr + 8#64) + BitVec.ofNat 64 0; simp)
      (by change 0 + 8 ≤ 8; decide) ?_
    rw [hLoadFn]
    -- Call fmtFn(valPtr, ab 0)
    refine wpOps_cons_callInd_world_erased (stSpec := shallowStateOfSep) (world := world1)
      (tgt := fmtFn) (spec := argV4Spec (ab 0))
      (F' := Shallow.interp (L := arm64V4Arch.logic) mem0)
      rfl (Or.inl ⟨rfl, rfl, ab 0, hab_al, hab_bnd, rfl⟩)
      (by
        dsimp only [argV4Spec]
        change (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ (argRes ∗ fm ∗ vt.recv dataPtr s false)) ∗ emp ⊢ _
        refine Entails.trans (Q := (argRes ∗ fm ∗ vt.recv dataPtr s false) ∗
            Shallow.interp (L := arm64V4Arch.logic) mem0) (by sep_perm) ?_
        exact sepConj_mono_left _ (pure_sepConj_intro_left
          ⟨by simp [BitVec.add_zero], hab_al, hab_bnd⟩ (Entails.refl _)))
      fun retVals1 => ?_
    dsimp only [argV4Spec]
    refine Entails.trans (by sep_perm : _ ⊢
        (∃ₛ failed1 : Bool, ∃ₛ s1 : σ,
          ⌜vt.onWrite s argBytes s1 failed1 ∧
            ∃ rv1 : BitVec 64, retVals1 = [.int .w64 rv1] ∧
              rv1.truncate 32 = (if failed1 then 1#32 else 0#32)⌝ ∗
          vt.recv dataPtr s1 failed1) ∗
        (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗ argRes ∗ fm)) ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun failed1 => ?_
    rw [sepExists_sepConj_left]; refine sepExists_elim fun s1 => ?_
    rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
    rintro ⟨hw1, rv1, rfl, hr1⟩
    wp_erased_steps
    rw [bit0_and_ne_zero_of_trunc32 hr1]
    cases failed1 with
    | true =>
      -- Block 31 -> Block 32 -> ret 1#64
      simp only [↓reduceIte]
      wp_erased_steps
      wp_erased_steps
      rw [← hargs_split, ← hab_split]
      refine Entails.trans (Q := fm ∗
          (ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
            ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn) ∗
            argRes ∗ vt.recv dataPtr s1 true))
        (by
          rw [fmtWriteMem_interp, hargs_split]
          refine Entails.trans (Q := (fm ∗
            (ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
              (ptsTo argsPtr adq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) adq (leBytes64 fmtFn)) ∗
              argRes ∗ vt.recv dataPtr s1 true)) ∗
            ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn)) (by sep_perm) ?_
          exact sepConj_elim_left _ _) ?_
      refine Entails.trans (sepConj_mono_left _ (reclaim_formatter_alloca (ab 0) dataPtr vt.vtablePtr)) ?_
      refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
      change _ ⊢ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24) ∗ _
      refine sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _)) ?_
      refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
      refine Entails.trans ?_ (sepExists_intro _ true)
      refine Entails.trans ?_ (sepExists_intro _ s1)
      exact pure_sepConj_intro_left ⟨Or.inl ⟨rfl, hw1⟩, rfl⟩ (Entails.refl _)
    | false =>
      -- Block 4 -> Block 5: load 0x01#8 at templatePtr + 1
      simp only [Bool.false_eq_true, ↓reduceIte]
      let world2 : WorldState SepProp :=
        { mem := mem0
          user := argRes ∗ fm ∗ vt.recv dataPtr s1 false }
      refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world2 ∗ emp)
        (by
          change _ ⊢ (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
            (argRes ∗ fm ∗ vt.recv dataPtr s1 false)) ∗ emp
          sep_perm) ?_
      wp_erased_steps
      wp_erased_steps
      refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world2)
        (oid := 0) (off := 1) rfl htpl_bnd hWs0 (by simp) (by change 1 + 1 ≤ 4; decide) ?_
      rw [hLoadTpl1]
      wp_erased_steps
      simp only [show (BitVec.zeroExtend 32 (1#8 : BitVec 8) == 0#32) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      simp only [show ((BitVec.zeroExtend 64 (1#8 : BitVec 8) &&& 128#64) != 0#64) = false from rfl,
        Bool.false_eq_true, ↓reduceIte]
      wp_erased_steps
      -- Block 6 (pass 2) -> Block 7: callInd vt.writeStrFn(dataPtr, templatePtr + 2, 1)
      let t0 := ptsTo templatePtr tdq [0xc0#8]
      let t1 := ptsTo (templatePtr + 1#64) tdq [0x01#8]
      let t2 := ptsTo (templatePtr + 2#64) tdq [0x0a#8]
      let t3 := ptsTo (templatePtr + 3#64) tdq [0x00#8]
      let argsP := ptsTo argsPtr adq (leBytes64 valPtr ++ leBytes64 fmtFn)
      refine wpOps_cons_callInd_world_erased (stSpec := shallowStateOfSep) (world := world2)
        (tgt := vt.writeStrFn) (spec := writeNlV4Spec s1)
        (F' := t0 ∗ t1 ∗ t3 ∗ argsP ∗ argRes ∗ fm)
        rfl (Or.inr ⟨rfl, rfl, s1, rfl⟩)
        (by
          dsimp only [writeNlV4Spec]
          change (Shallow.interp (L := arm64V4Arch.logic) mem0 ∗
            (argRes ∗ fm ∗ vt.recv dataPtr s1 false)) ∗ emp ⊢ _
          rw [fmtWriteMem_interp, htpl_split]
          dsimp only [t0, t1, t2, t3, argsP]
          rw [hargs_split]
          refine Entails.trans (Q := ((ptsTo (templatePtr + 2#64) tdq [0x0a#8] ∗ vt.recv dataPtr s1 false) ∗
            (ptsTo templatePtr tdq [0xc0#8] ∗ ptsTo (templatePtr + 1#64) tdq [0x01#8] ∗
              ptsTo (templatePtr + 3#64) tdq [0x00#8] ∗
              (ptsTo argsPtr adq (leBytes64 valPtr) ∗ ptsTo (argsPtr + 8#64) adq (leBytes64 fmtFn)) ∗
              argRes ∗ fm)) ∗
            ptsTo (vt.vtablePtr + 24#64) .discarded (leBytes64 vt.writeStrFn)) (by sep_perm) ?_
          refine Entails.trans (sepConj_elim_left _ _) ?_
          exact sepConj_mono_left _ (pure_sepConj_intro_left
            ⟨by simp [BitVec.zero_or, BitVec.add_assoc], hnl_bnd⟩ (Entails.refl _)))
        fun retVals2 => ?_
      dsimp only [writeNlV4Spec]
      refine Entails.trans (Q :=
          (∃ₛ failed2 : Bool, ∃ₛ s2 : σ,
            ⌜vt.onWrite s1 [0x0a#8] s2 failed2 ∧
              ∃ rv2 : BitVec 64, retVals2 = [.int .w64 rv2] ∧
                rv2.truncate 32 = (if failed2 then 1#32 else 0#32)⌝ ∗
            vt.recv dataPtr s2 failed2) ∗
          (ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗ argsP ∗ argRes ∗ fm))
        (by
          rw [htpl_split]; dsimp only [t0, t1, t2, t3]; sep_perm) ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun failed2 => ?_
      rw [sepExists_sepConj_left]; refine sepExists_elim fun s2 => ?_
      rw [sepConj_assoc]; refine pure_sepConj_elim_left ?_
      rintro ⟨hw2, rv2, rfl, hr2⟩
      wp_erased_steps
      rw [bit0_and_ne_zero_of_trunc32 hr2]
      cases failed2 with
      | true =>
        -- Block 31 -> Block 32 -> ret 1#64
        simp only [↓reduceIte]
        wp_erased_steps
        wp_erased_steps
        rw [← hargs_split, ← hab_split]
        refine Entails.trans (Q := fm ∗
            (ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
              argsP ∗ argRes ∗ vt.recv dataPtr s2 true)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (reclaim_formatter_alloca (ab 0) dataPtr vt.vtablePtr)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        change _ ⊢ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24) ∗ _
        refine sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ true)
        refine Entails.trans ?_ (sepExists_intro _ s2)
        exact pure_sepConj_intro_left ⟨Or.inr ⟨s1, hw1, hw2⟩, rfl⟩ (Entails.refl _)
      | false =>
        -- Block 8 -> Block 5 (pass 2): load 0x00#8 at templatePtr + 3 -> Block 30 -> Block 32 -> ret 0#64
        simp only [Bool.false_eq_true, ↓reduceIte]
        let mem3 := memStateSingleImmut tdq templatePtr [0xc0#8, 0x01#8, 0x0a#8, 0x00#8]
        have hWs3 : mem3.WellSized :=
          memStateSingleImmut_wellSized tdq templatePtr [0xc0#8, 0x01#8, 0x0a#8, 0x00#8]
        have hLoadTpl3 : mem3.loadVal .w8 ⟨0, 3, 1⟩ = .int .w8 0x00#8 := by
          refine loadVal_w8_eq ?_; rfl
        let world3 : WorldState SepProp :=
          { mem := mem3
            user := argsP ∗ argRes ∗ fm ∗ vt.recv dataPtr s2 false }
        refine Entails.trans (Q := Shallow.interpWorld (L := arm64V4Arch.logic) shallowStateOfSep world3 ∗ emp)
          (by
            change _ ⊢ ((ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗ emp) ∗
              (argsP ∗ argRes ∗ fm ∗ vt.recv dataPtr s2 false)) ∗ emp
            sep_perm) ?_
        wp_erased_steps
        wp_erased_steps
        refine wpOps_cons_load_world_off_erased (stSpec := shallowStateOfSep) (world := world3)
          (oid := 0) (off := 3) rfl htpl_bnd hWs3
          (by simp [BitVec.zero_or, BitVec.add_assoc])
          (by change 3 + 1 ≤ 4; decide) ?_
        rw [hLoadTpl3]
        wp_erased_steps
        simp only [show (BitVec.zeroExtend 32 (0#8 : BitVec 8) == 0#32) = true from rfl, ↓reduceIte]
        wp_erased_steps
        wp_erased_steps
        rw [← hargs_split, ← hab_split]
        refine Entails.trans (Q := fm ∗
            (ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗
              argsP ∗ argRes ∗ vt.recv dataPtr s2 false))
          (by
            change ((ptsTo templatePtr tdq [0xc0#8, 0x01#8, 0x0a#8, 0x00#8] ∗ emp) ∗
              (argsP ∗ argRes ∗ fm ∗ vt.recv dataPtr s2 false)) ∗ emp ⊢ _
            sep_perm) ?_
        refine Entails.trans (sepConj_mono_left _ (reclaim_formatter_alloca (ab 0) dataPtr vt.vtablePtr)) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
        change _ ⊢ (⌜(ab 0).toNat + 24 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 24) ∗ _
        refine sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _)) ?_
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        refine Entails.trans ?_ (sepExists_intro _ false)
        refine Entails.trans ?_ (sepExists_intro _ s2)
        exact pure_sepConj_intro_left ⟨Or.inr ⟨s1, hw1, hw2⟩, rfl⟩ (Entails.refl _)
  intro rb cap hsp hcap
  apply Reaches.dupl_pers (C := ctx)
  refine Reaches.mono_pre ?_ (hokCtx rb cap hsp hcap)
  dsimp only [abiSpecCtx]
  sep_perm

/-- Symbol-level `AbiCallOk` for `core::fmt::write` (`_RNvNtCs2kXltWtc1W_4core3fmt5write`). -/
@[fn_spec "_RNvNtCs2kXltWtc1W_4core3fmt5write"]
theorem fmt_write_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (argStackNeed : Nat) (argRes : SepProp) (argBytes : List (BitVec 8))
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr fmtFn : BitVec 64) (adq : Dfrac) (s : σ)
    (hsym : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" =
      pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hfmt_fn : ∀ (fmtPtr : BitVec 64), fmtPtr.toNat % 8 = 0 → fmtPtr.toNat + 24 ≤ 2 ^ 64 →
      AbiCallOk onExit fmtFn ctx (fmtArgSpec vt argStackNeed argRes argBytes valPtr fmtPtr dataPtr s)) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteSpec vt argStackNeed argRes argBytes dataPtr templatePtr tdq argsPtr valPtr fmtFn adq s) := by
  rw [hsym]
  exact fmt_write_atom_ok onExit pl ctx vt argStackNeed argRes argBytes dataPtr templatePtr tdq
    argsPtr valPtr fmtFn adq s hcode hfmt_fn

/-- Concrete `<u64 as Display>::fmt` instantiation of `fmt_write_sym_ok` for `print_u64` / `Stdout::write_fmt`. -/
theorem fmt_write_u64_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] {σ : Type} (vt : FmtWriteVtable onExit ctx σ)
    (dataPtr templatePtr : BitVec 64) (tdq : Dfrac) (argsPtr valPtr : BitVec 64) (adq vdq : Dfrac) (v : BitVec 64) (s : σ)
    (hval_align : valPtr.toNat % 8 = 0)
    (hsym_fw : pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write" = pl.atomAddr rNvNtCs2kXltWtc1W_4core3fmt5writeAtom.id)
    (hcode_fw : ctx ⊢ CodeAtomLoaded rNvNtCs2kXltWtc1W_4core3fmt5writeAtom pl)
    (hsym_disp : pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt" =
      pl.atomAddr rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id)
    (hcode_disp : ctx ⊢ CodeAtomLoaded rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom pl)
    (hcode_inner : ctx ⊢ CodeAtomLoaded rNvMsf_NtNtNtCs2kXltWtc1W_4core3fmt3num3impy10_fmt_innerAtom pl)
    (hlut : ctx ⊢ RODataAtomLoaded lanon_fe0c0691ff623cd80f0c4f27dbaa1bcc_203Atom pl)
    (hsym_pad : pl.symAddr "_RNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integral" =
      pl.atomAddr rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id)
    (hcode_pad : ctx ⊢ CodeAtomLoaded rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom pl)
    (hcode_wp : ctx ⊢ CodeAtomLoaded rNvNvMsa_NtCs2kXltWtc1W_4core3fmtNtB7_9Formatter12pad_integral12write_prefixAtom pl)
    (hven_inner : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x2c = none)
    (hven_pad : pl.veneerAt rNvXsd_NtNtNtCs2kXltWtc1W_4core3fmt3num3impyNtB9_7Display3fmtAtom.id 0x48 = none)
    (hven_wp : pl.veneerAt rNvMsa_NtCs2kXltWtc1W_4core3fmtNtB5_9Formatter12pad_integralAtom.id 0x88 = none) :
    AbiCallOk onExit (pl.symAddr "_RNvNtCs2kXltWtc1W_4core3fmt5write") ctx
      (fmtWriteSpec vt (80 + Nat.max 160 vt.stackNeed) (ptsToU64 valPtr vdq v) (formatDecimalNat v.toNat)
        dataPtr templatePtr tdq argsPtr valPtr
        (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt") adq s) := by
  refine fmt_write_sym_ok onExit pl ctx vt (80 + Nat.max 160 vt.stackNeed)
    (ptsToU64 valPtr vdq v) (formatDecimalNat v.toNat) dataPtr templatePtr tdq argsPtr valPtr
    (pl.symAddr "_RNvXsi_NtNtNtCs2kXltWtc1W_4core3fmt3num3impjNtB9_7Display3fmt") adq s
    hsym_fw hcode_fw fun fmtPtr hfmt_align hfmt_bnd => ?_
  refine AbiCallOk.conseq
    (spec := displayU64Spec vt valPtr vdq v fmtPtr dataPtr .full defaultFmtFlags 0#16 s)
    (Nat.le_refl _) (fun rb => ?_) (fun _ _ => Entails.refl _)
    (display_u64_sym_ok onExit pl ctx vt valPtr vdq v fmtPtr dataPtr .full
      defaultFmtFlags 0#16 s hsym_disp hcode_disp hcode_inner hlut hsym_pad hcode_pad hcode_wp
      hven_inner hven_pad hven_wp)
  dsimp only [fmtArgSpec, displayU64Spec]
  exact pure_sepConj_elim_left fun ⟨hx0, hx1⟩ =>
    pure_sepConj_intro_left ⟨hx0, hx1, hval_align, hfmt_align, hfmt_bnd, by decide, by decide⟩ (Entails.refl _)

end

end VerifiedLibraries.RustStd
