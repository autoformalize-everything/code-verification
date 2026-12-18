/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom
public import BugInjection.Proofs.Computational.Tier1a.AtomTransfer

/-!
# Batch Sub-Atom Window Transfer (`SubAtomTransfer`)

Combines `SpqrSendStateEncodeSubAtom.codeAtomLoaded_subAtom` with
`AtomTransfer.codeAtomLoaded_transfer_relocs` for batch sub-atom discharge.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer

open AtomSep (
  AbiCallOk AbiSpec Entails Reaches SepPersistent SepProp emp pers_dup
  sepConj_elim_left sepConj_elim_right sepConj_emp sepConj_mono sepConj_mono_left
)
open AtomSep.ObjLink (AtomId CodeAtom CodeAtomLoaded LinkPlacement)
open LibsignalBinary.Proofs.Cli.SpqrSendStateEncodeSubAtom (
  carveSubAtom checkSubCodeAtom codeAtomLoaded_subAtom shiftAtomPl
  shiftAtomPl_atomAddr_ne shiftAtomPl_atomAddr_self shiftAtomPl_no_veneers
)
open BugInjection.Proofs.Computational.Tier1a.AtomTransfer (
  codeAtomLoaded_transfer_relocs relocsEquivAtPl
)

theorem codeAtomLoaded_subAtom_transfer
    {parent sub : CodeAtom} {pl1 pl2 : LinkPlacement}
    {dstParentId : AtomId} {startOff : Nat}
    (hbase : pl1.atomAddr parent.id = pl2.atomAddr dstParentId)
    (hcarve : checkSubCodeAtom parent
        (carveSubAtom parent "__raw_sub" startOff sub.bytes.length) startOff = true)
    (hbytes : (carveSubAtom parent "__raw_sub" startOff sub.bytes.length).bytes = sub.bytes)
    (halign : sub.align = 4)
    (hrel : relocsEquivAtPl
        (shiftAtomPl pl1 parent.id { unit := "__raw_sub", idx := startOff } startOff)
        (shiftAtomPl pl2 dstParentId sub.id startOff)
        { unit := "__raw_sub", idx := startOff } sub.id
        (carveSubAtom parent "__raw_sub" startOff sub.bytes.length).relocs sub.relocs = true) :
    CodeAtomLoaded parent pl1 ⊢
      CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) :=
  Entails.trans (codeAtomLoaded_subAtom hcarve)
    (codeAtomLoaded_transfer_relocs (by simp [shiftAtomPl_atomAddr_self, hbase])
      hbytes halign.symm hrel)

def subAtomsLoaded (pl2 : LinkPlacement) (dstParentId : AtomId) :
    List (Nat × CodeAtom) → SepProp
  | [] => emp
  | (startOff, sub) :: rest =>
    CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) ∗
      subAtomsLoaded pl2 dstParentId rest

noncomputable def subAtomWindowChecksOk (parent : CodeAtom) (pl1 pl2 : LinkPlacement)
    (dstParentId : AtomId) (wins : List (Nat × CodeAtom)) : Bool :=
  wins.all fun (startOff, sub) =>
    let raw := carveSubAtom parent "__raw_sub" startOff sub.bytes.length
    checkSubCodeAtom parent raw startOff && (raw.bytes == sub.bytes) && (sub.align == 4) &&
    relocsEquivAtPl (shiftAtomPl pl1 parent.id raw.id startOff)
      (shiftAtomPl pl2 dstParentId sub.id startOff) raw.id sub.id raw.relocs sub.relocs

theorem codeAtomLoaded_subAtoms_transfer
    {parent : CodeAtom} {pl1 pl2 : LinkPlacement} {dstParentId : AtomId}
    {wins : List (Nat × CodeAtom)}
    (hbase : pl1.atomAddr parent.id = pl2.atomAddr dstParentId)
    (hok : subAtomWindowChecksOk parent pl1 pl2 dstParentId wins = true) :
    CodeAtomLoaded parent pl1 ⊢ subAtomsLoaded pl2 dstParentId wins := by
  induction wins with
  | nil => exact Entails.trans (Entails.of_eq (sepConj_emp _).symm) (sepConj_elim_right _ _)
  | cons w rest ih =>
    rcases w with ⟨startOff, sub⟩
    unfold subAtomWindowChecksOk at hok
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨⟨⟨⟨hcarve, hbytes⟩, halign⟩, hrel⟩, hrest⟩
    exact Entails.trans (Entails.of_eq (pers_dup (CodeAtomLoaded parent pl1)))
      (sepConj_mono (codeAtomLoaded_subAtom_transfer hbase hcarve hbytes halign hrel) (ih hrest))

instance instSepPersistentSubAtomsLoaded (pl2 : LinkPlacement)
    (dstParentId : AtomId) (wins : List (Nat × CodeAtom)) :
    SepPersistent (subAtomsLoaded pl2 dstParentId wins) := by
  induction wins with
  | nil => dsimp only [subAtomsLoaded]; infer_instance
  | cons w _ ih => rcases w with ⟨_, _⟩; dsimp only [subAtomsLoaded]; infer_instance

theorem subAtomsLoaded_mem {pl2 : LinkPlacement} {dstParentId : AtomId}
    {wins : List (Nat × CodeAtom)} {startOff : Nat} {sub : CodeAtom}
    (hmem : (startOff, sub) ∈ wins) :
    subAtomsLoaded pl2 dstParentId wins ⊢
      CodeAtomLoaded sub (shiftAtomPl pl2 dstParentId sub.id startOff) := by
  induction wins with
  | nil => cases hmem
  | cons w _ ih =>
    rcases w with ⟨_, _⟩; dsimp only [subAtomsLoaded]
    cases hmem with
    | head => exact sepConj_elim_left _ _
    | tail _ h => exact Entails.trans (sepConj_elim_right _ _) (ih h)

theorem liftSubSymOk {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {parentId : AtomId} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {sym : String} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx spec) :
    AbiCallOk onExit ((shiftAtomPl pl parentId subAtom.id startOff).symAddr sym)
      (CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) spec :=
  AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem liftSubAtomOk {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {parentId : AtomId} {ctx : SepProp}
    (subAtom : CodeAtom) (startOff : Nat) {calleeId : AtomId} {spec : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr calleeId) ctx spec)
    (hne : calleeId ≠ subAtom.id := by decide) :
    AbiCallOk onExit ((shiftAtomPl pl parentId subAtom.id startOff).atomAddr calleeId)
      (CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff) ∗ ctx) spec := by
  rw [shiftAtomPl_atomAddr_ne pl parentId subAtom.id calleeId startOff hne]
  exact AbiCallOk.mono_ctx (sepConj_elim_right _ _) h

theorem reaches_with_subWindow {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pl : LinkPlacement} {parentId : AtomId} {ctx rest : SepProp} [SepPersistent ctx]
    (subAtom : CodeAtom) (startOff localOff : Nat) {offBv : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hven : ∀ id off, pl.veneerAt id off = none)
    (hsub : ctx ⊢ CodeAtomLoaded subAtom (shiftAtomPl pl parentId subAtom.id startOff))
    (hoff : offBv = BitVec.ofNat 64 (startOff + localOff) := by rfl)
    (hperm : P ⊢ ctx ∗ rest)
    (hk :
      let plSub := shiftAtomPl pl parentId subAtom.id startOff
      let ctxSub := CodeAtomLoaded subAtom plSub ∗ ctx
      [SepPersistent ctxSub] → (ctxSub ⊢ CodeAtomLoaded subAtom plSub) →
      (∀ id off, plSub.veneerAt id off = none) →
      Reaches onExit (plSub.atomAddr subAtom.id + BitVec.ofNat 64 localOff) (ctxSub ∗ rest) post) :
    Reaches onExit (pl.atomAddr parentId + offBv) P post := by
  rw [hoff, show pl.atomAddr parentId + BitVec.ofNat 64 (startOff + localOff) =
      (shiftAtomPl pl parentId subAtom.id startOff).atomAddr subAtom.id +
        BitVec.ofNat 64 localOff by
    rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc, ← BitVec.ofNat_add]]
  exact Reaches.mono_pre
    (Entails.trans hperm (sepConj_mono_left rest
      (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_left ctx hsub))))
    (hk (sepConj_elim_left _ _) (shiftAtomPl_no_veneers hven))

end BugInjection.Proofs.Computational.Tier1a.SubAtomTransfer
