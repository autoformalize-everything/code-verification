/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.World
public import ProofLib.Core.GroundDefs
public import ProofLib.Core.GroundBridgeCore
public import Iris.BI.DerivedLaws

/-!
# AArch64 Ground Partial-Heap Bridge & Adequacy (`ProofLib.Core.GroundBridge`)

- **Layer / Role**: Internal engine model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core` and forbidden everywhere else by `tcb-map`).
- **Purpose**: Instantiates the ISA-neutral ground-heap ↔ `WorldURCore` bridge from
  `ProofLib.Core.GroundBridgeCore` for AArch64 (`arm64LinuxCpuView`, `Arm64.RegWidth`,
  `MachineRegs`, `Arm64.State`):
  1. Exact embedding `groundWorld : GroundHeap → WorldUR` and projection
     `extractGroundHeap : Memory → MachineFrag → GhostUR → GroundHeap`.
  2. State-independent exact holding predicate `GroundHoldsExactRaw` and state-indexed holding
     predicate `GroundHoldsAtRaw` with introduction, peeling, framing, and `bupd` elimination
     rules.
  3. World-level continuation extraction (`ground_continuation_extract_raw`) and initial-state
     satisfaction (`ground_initial_sat_raw`) helpers for ground adequacy.
-/

set_option autoImplicit false

@[expose] public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## Exact Embedding `GroundHeap → WorldUR` -/

/-- Pure-data `MachineFrag` owning only `dataMem` from a ground physical map. -/
def groundPhysFrag (phys : BitVec 64 → Option GroundCell) : MachineFrag :=
  { dataMem := fun a => (phys a).map groundCellToDataCell, os := {} }

theorem groundPhysFrag_empty : groundPhysFrag (fun _ => none) = Iris.UORA.unit :=
  groundPhysFragCore_empty

theorem machineRelProp_groundPhysFrag {s : State} {phys : BitVec 64 → Option GroundCell}
    (hm : GroundHeap.PhysMatches phys s.mem) :
    MachineRelProp s (groundPhysFrag phys) :=
  machineRelPropCore_groundPhysFragCore arm64LinuxCpuView hm

theorem groundPhysFrag_op_of_disjoint {h1 h2 : GroundHeap} (hd : h1.Disjoint h2) :
    groundPhysFrag (h1.union h2).phys = groundPhysFrag h1.phys • groundPhysFrag h2.phys :=
  groundPhysFragCore_op_of_disjoint hd

/-- Embed a valid `GroundHeap` into `WorldUR`. -/
noncomputable def groundWorld (h : GroundHeap) (hv : h.GhostValid) : WorldUR :=
  (◯V (groundPhysFrag h.phys), ((Iris.UORA.unit : StopTraceUR), groundGhostUR h hv))

theorem groundWorld_empty :
    groundWorld GroundHeap.empty GroundHeap.empty_ghostValid = Iris.UORA.unit :=
  groundWorldCore_empty arm64LinuxCpuView RegWidth

theorem groundWorld_op_of_disjoint {h1 h2 : GroundHeap}
    (hd : h1.Disjoint h2) (hv1 : h1.GhostValid) (hv2 : h2.GhostValid) :
    groundWorld (h1.union h2) (GroundHeap.ghostValid_union hd hv1 hv2) =
      groundWorld h1 hv1 • groundWorld h2 hv2 :=
  groundWorldCore_op_of_disjoint arm64LinuxCpuView RegWidth hd hv1 hv2

theorem worldUR_validN_of_rel_ghost {s : State} {f : MachineFrag} {g : GhostUR}
    (hva : UserVaMapped s.mem) (hsig : SigStateInv s)
    (hrel : MachineRelProp s f) (hg : ✓{0} g) :
    ✓{0} ((◯V f, ((Iris.UORA.unit : StopTraceUR), g)) : WorldUR) :=
  worldURCore_validN_of_rel_ghost arm64LinuxCpuView RegWidth hva hsig hrel hg

theorem groundWorld_validN_of_matches {s : State} {h : GroundHeap}
    (hva : UserVaMapped s.mem) (hsig : SigStateInv s) (hm : h.Matches s.mem) :
    ✓{0} (groundWorld h hm.2) :=
  groundWorldCore_validN_of_matches arm64LinuxCpuView RegWidth hva hsig hm

/-! ## Projection `WorldUR → GroundHeap` (`extractGroundHeap`) -/

/-- Extract a `GroundHeap` from a concrete `(m, f, g)` triple. -/
noncomputable def extractGroundHeap (m : Memory) (f : MachineFrag) (g : GhostUR) : GroundHeap where
  phys := physOfDataMem m f.dataMem
  auth := authOfGhost g
  frag := fragOfGhost g

theorem physOfDataMem_matches {s : State} {f : MachineFrag} (hrel : MachineRelProp s f) :
    GroundHeap.PhysMatches (physOfDataMem s.mem f.dataMem) s.mem :=
  physOfDataMem_matches_core arm64LinuxCpuView hrel

theorem ghostOf_ghostValid {m : Memory} {f : MachineFrag} {g : GhostUR} (hg : ✓{0} g) :
    (extractGroundHeap m f g).GhostValid :=
  ghostOf_ghostValid_core hg

theorem extractGroundHeap_matches {s : State} {f : MachineFrag} {g : GhostUR}
    (hrel : MachineRelProp s f) (hg : ✓{0} g) :
    (extractGroundHeap s.mem f g).Matches s.mem :=
  extractGroundHeapCore_matches arm64LinuxCpuView hrel hg

theorem extractGroundHeap_groundWorld {m : Memory} {h : GroundHeap}
    (hm : h.Matches m) :
    extractGroundHeap m (groundPhysFrag h.phys) (groundGhostUR h hm.2) = h :=
  extractGroundHeapCore_groundWorld hm

/-! ## Composition & Compatibility Lemmas -/

theorem machineRelProp_op_groundPhys {s : State} {f : MachineFrag}
    {phys : BitVec 64 → Option GroundCell}
    (hrel : MachineRelProp s f)
    (hm : GroundHeap.PhysMatches phys s.mem)
    (hdisj : ∀ a, physOfDataMem s.mem f.dataMem a = none ∨ phys a = none ∨
      ∃ b, physOfDataMem s.mem f.dataMem a = some (.ro b) ∧ phys a = some (.ro b)) :
    MachineRelProp s (f • groundPhysFrag phys) :=
  machineRelPropCore_op_groundPhys arm64LinuxCpuView hrel hm hdisj

/-- Frozen read-only/read-execute pool fragment over `frozenDom` (identical to `memPoolFrag`
    whenever `frozenDom` contains only non-`lazyFree` `Perm.rx` / `Perm.ro` bytes). -/
def frozenPoolFrag (m : Memory) (frozenDom : BitVec 64 → Bool) : MachineFrag where
  dataMem := fun a =>
    if frozenDom a && (m.perm a == some Perm.ro || m.perm a == some Perm.rx) && !m.isLazyFree a then
      some (.inr (.discard, Iris.toAgree ⟨m.read8 a⟩))
    else
      none
  codeMem := fun a =>
    if frozenDom a && m.perm a == some Perm.rx && !m.isLazyFree a then
      some (Iris.toAgree ⟨m.read8 a⟩)
    else
      none
  os := {}

theorem frozenPoolFrag_idemp (m : Memory) (frozenDom : BitVec 64 → Bool) :
    frozenPoolFrag m frozenDom • frozenPoolFrag m frozenDom = frozenPoolFrag m frozenDom :=
  frozenPoolFragCore_idemp m frozenDom

theorem machineRelProp_op_frozenPool {s : State} {f : MachineFrag} {frozenDom : BitVec 64 → Bool}
    (hrel : MachineRelProp s f)
    (hfrozen : ∀ a, frozenDom a = true →
      (s.mem.perm a = some Perm.rx ∨ s.mem.perm a = some Perm.ro) ∧ s.mem.isLazyFree a = false) :
    MachineRelProp s (frozenPoolFrag s.mem frozenDom • f) :=
  machineRelPropCore_op_frozenPool arm64LinuxCpuView hrel hfrozen

theorem machineRelProp_op_regs {s : State} {f : MachineFrag}
    (hregs_none : f.regs = none) (hrel : MachineRelProp s f) :
    MachineRelProp s (fragRegs (MachineRegs.ofState s) • f) :=
  machineRelPropCore_op_regs arm64LinuxCpuView hregs_none hrel

/-! ## Disjointness & Sub-Heap Extraction from Products -/

theorem extractGroundHeap_disjoint_groundWorld {s : State} {f : MachineFrag} {g : GhostUR}
    {hf : GroundHeap} {hfv : hf.GhostValid}
    (hrel : MachineRelProp s (f • groundPhysFrag hf.phys))
    (hg : ✓{0} (g • groundGhostUR hf hfv)) :
    (extractGroundHeap s.mem f g).Disjoint hf :=
  extractGroundHeapCore_disjoint_groundWorld arm64LinuxCpuView hrel hg

theorem extractGroundHeap_sub_op_groundWorld {s : State} {f : MachineFrag} {g : GhostUR}
    {h1 : GroundHeap} {hv1 : h1.GhostValid}
    (hrel : MachineRelProp s (groundPhysFrag h1.phys • f))
    (hg : ✓{0} (groundGhostUR h1 hv1 • g)) :
    (h1.union (extractGroundHeap s.mem f g)).Sub
      (extractGroundHeap s.mem (groundPhysFrag h1.phys • f) (groundGhostUR h1 hv1 • g)) :=
  extractGroundHeapCore_sub_op_groundWorld arm64LinuxCpuView hrel hg

/-! ## Exact & State-Indexed Holding Predicates (`GroundHoldsExactRaw`, `GroundHoldsAtRaw`) -/

/-- State-independent exact holding predicate: `P` holds directly at `groundWorld h hv`. -/
def GroundHoldsExactRaw (h : GroundHeap) (P : Iris.UPred WorldUR) : Prop :=
  GroundHoldsExactCore arm64LinuxCpuView RegWidth h P

/-- State-indexed holding predicate: `P` holds at some valid `(◯V f, ε, g)` matching `s` and
    projecting to `h` with `f.regs = none`. -/
def GroundHoldsAtRaw (s : State) (h : GroundHeap) (P : Iris.UPred WorldUR) : Prop :=
  GroundHoldsAtRawCore arm64LinuxCpuView RegWidth s h P

namespace GroundHoldsExactRaw

theorem ghostValid {h : GroundHeap} {P : Iris.UPred WorldUR} (hp : GroundHoldsExactRaw h P) :
    h.GhostValid :=
  GroundHoldsExactCore.ghostValid hp

theorem entails {h : GroundHeap} {P Q : Iris.UPred WorldUR}
    (hent : P ⊢ Q) (hp : GroundHoldsExactRaw h P) : GroundHoldsExactRaw h Q :=
  GroundHoldsExactCore.entails hent hp

theorem emp : GroundHoldsExactRaw GroundHeap.empty iprop(emp) :=
  GroundHoldsExactCore.emp arm64LinuxCpuView RegWidth

theorem pure {φ : Prop} (hφ : φ) : GroundHoldsExactRaw GroundHeap.empty iprop(⌜φ⌝) :=
  GroundHoldsExactCore.pure arm64LinuxCpuView RegWidth hφ

theorem ownM {h : GroundHeap} (hv : h.GhostValid) :
    GroundHoldsExactRaw h (UPred.ownM (groundWorld h hv)) :=
  GroundHoldsExactCore.ownM arm64LinuxCpuView RegWidth hv

theorem sep {h1 h2 : GroundHeap} {P1 P2 : Iris.UPred WorldUR}
    (hd : h1.Disjoint h2)
    (hp1 : GroundHoldsExactRaw h1 P1) (hp2 : GroundHoldsExactRaw h2 P2) :
    GroundHoldsExactRaw (h1.union h2) iprop(P1 ∗ P2) :=
  GroundHoldsExactCore.sep hd hp1 hp2

theorem exists_intro {α : Sort _} {h : GroundHeap} {Φ : α → Iris.UPred WorldUR}
    (x : α) (hp : GroundHoldsExactRaw h (Φ x)) :
    GroundHoldsExactRaw h iprop(∃ y, Φ y) :=
  GroundHoldsExactCore.exists_intro x hp

theorem to_holdsAt {s : State} {h : GroundHeap} {P : Iris.UPred WorldUR}
    (hva : UserVaMapped s.mem) (hsig : SigStateInv s) (hm : h.Matches s.mem)
    (hp : GroundHoldsExactRaw h P) :
    GroundHoldsAtRaw s h P :=
  GroundHoldsExactCore.to_holdsAt hva hsig hm hp

theorem sep_holdsAt {s : State} {h1 h2 : GroundHeap} {P1 P2 : Iris.UPred WorldUR}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches s.mem)
    (hp1 : GroundHoldsExactRaw h1 P1) (hp2 : GroundHoldsAtRaw s h2 P2) :
    GroundHoldsAtRaw s (h1.union h2) iprop(P1 ∗ P2) :=
  GroundHoldsExactCore.sep_holdsAt hd hm1 hp1 hp2

theorem or_intro_left {h : GroundHeap} {P Q : Iris.UPred WorldUR}
    (hp : GroundHoldsExactRaw h P) : GroundHoldsExactRaw h iprop(P ∨ Q) :=
  GroundHoldsExactCore.or_intro_left hp

theorem or_intro_right {h : GroundHeap} {P Q : Iris.UPred WorldUR}
    (hq : GroundHoldsExactRaw h Q) : GroundHoldsExactRaw h iprop(P ∨ Q) :=
  GroundHoldsExactCore.or_intro_right hq

end GroundHoldsExactRaw

namespace GroundHoldsAtRaw

theorem or_elim {s : State} {h : GroundHeap} {P Q : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(P ∨ Q)) :
    GroundHoldsAtRaw s h P ∨ GroundHoldsAtRaw s h Q :=
  GroundHoldsAtRawCore.or_elim hp

theorem matches_mem {s : State} {h : GroundHeap} {P : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h P) : h.Matches s.mem :=
  GroundHoldsAtRawCore.matches_mem hp

theorem entails {s : State} {h : GroundHeap} {P Q : Iris.UPred WorldUR}
    (hent : P ⊢ Q) (hp : GroundHoldsAtRaw s h P) : GroundHoldsAtRaw s h Q :=
  GroundHoldsAtRawCore.entails hent hp

theorem exists_elim {α : Sort _} {s : State} {h : GroundHeap} {Φ : α → Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(∃ x, Φ x)) :
    ∃ x : α, GroundHoldsAtRaw s h (Φ x) :=
  GroundHoldsAtRawCore.exists_elim hp

theorem pure_elim {s : State} {h : GroundHeap} {φ : Prop}
    (hp : GroundHoldsAtRaw s h iprop(⌜φ⌝)) : φ :=
  GroundHoldsAtRawCore.pure_elim hp

theorem pure_sep_elim {s : State} {h : GroundHeap} {φ : Prop} {P : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(⌜φ⌝ ∗ P)) : φ ∧ GroundHoldsAtRaw s h P :=
  GroundHoldsAtRawCore.pure_sep_elim hp

/-- Exact peeling of an `ownM (groundWorld h1 hv1)` left conjunct with zero excess junk. -/
theorem peel_ownM {s : State} {h h1 : GroundHeap} {hv1 : h1.GhostValid} {P2 : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(UPred.ownM (groundWorld h1 hv1) ∗ P2)) :
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRaw s h2 P2 :=
  GroundHoldsAtRawCore.peel_ownM hp

/-- Peel a `ptsToUninit` / `fragPtsToUninit` left conjunct cleanly with zero excess junk. -/
theorem peel_fragPtsToUninit {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred WorldUR} (hlen : len ≤ 2 ^ 64)
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragPtsToUninit addr len) ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw (s.mem.read8 a)) else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAtRaw s h2 P2 :=
  GroundHoldsAtRawCore.peel_fragPtsToUninit hlen hp

theorem fragPtsTo_len_le {s : State} {h : GroundHeap} {addr : BitVec 64} {dq : Iris.DFrac}
    {bs : List (BitVec 8)} {P2 : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragPtsTo addr dq bs) ∗ P2)) :
    bs.length ≤ 2 ^ 64 :=
  GroundHoldsAtRawCore.fragPtsTo_len_le hp

theorem fragPtsToUninit_len_le {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragPtsToUninit addr len) ∗ P2)) :
    len ≤ 2 ^ 64 :=
  GroundHoldsAtRawCore.fragPtsToUninit_len_le hp

theorem fragProtNone_len_le {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragProtNone addr len) ∗ P2)) :
    len ≤ 2 ^ 64 :=
  GroundHoldsAtRawCore.fragProtNone_len_le hp

theorem fragLazyFree_len_le {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : Iris.UPred WorldUR}
    (hp : GroundHoldsAtRaw s h iprop(ownFrag (fragLazyFree addr len) ∗ P2)) :
    len ≤ 2 ^ 64 :=
  GroundHoldsAtRawCore.fragLazyFree_len_le hp

theorem codeAt_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtRaw s h (ownFrag (fragCodeAt addr bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      s.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi :=
  GroundHoldsAtRawCore.codeAt_sound hp

theorem ptsTo_discarded_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAtRaw s h (ownFrag (fragPtsTo addr .discard bs))) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      (s.mem.perm (addr + BitVec.ofNat 64 i)).r = true ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi :=
  GroundHoldsAtRawCore.ptsTo_discarded_sound hp

theorem tpidrOwn_sound {s : State} {h : GroundHeap} {dq : Iris.DFrac} {tp : BitVec 64}
    (hp : GroundHoldsAtRaw s h (ownFrag (fragTpidr dq tp))) :
    s.tpidrEl0 = tp :=
  GroundHoldsAtRawCore.tpidrOwn_sound hp

theorem tpidrOwn_full_holdsAt {s : State}
    (hva : UserVaMapped s.mem) (hsig : SigStateInv s) :
    GroundHoldsAtRaw s GroundHeap.empty (ownFrag (fragTpidr (.own 1) s.tpidrEl0)) :=
  GroundHoldsAtRawCore.tpidrOwn_full_holdsAt arm64LinuxCpuView RegWidth hva hsig

/-- Eliminate `bupd` from any valid initial fragment `f0` into a `GroundHoldsAtRaw` witness. -/
theorem of_frag_bupd {s0 : State} {f0 : MachineFrag} {rb : MachineRegs}
    {P : Iris.UPred WorldUR} (hns : NoStopUPred P)
    (hva : UserVaMapped s0.mem) (hsig : SigStateInv s0) (hrel0 : MachineRelProp s0 f0)
    (hupd : ownFrag f0 ⊢ |==> iprop(ownFrag (fragRegs rb) ∗ P)) :
    rb = MachineRegs.ofState s0 ∧ ∃ h, h.Matches s0.mem ∧ GroundHoldsAtRaw s0 h P :=
  GroundHoldsAtRawCore.of_frag_bupd hns hva hsig hrel0 hupd

end GroundHoldsAtRaw

/-! ## Raw Exact-Fragment Helpers for Ground Construction -/

theorem groundPhysFrag_fragPtsTo_full (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFrag (fun a =>
      if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none) =
      fragPtsTo addr (.own 1) bs :=
  groundPhysFragCore_fragPtsTo_full addr bs hlen

theorem groundPhysFrag_fragPtsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) :
    groundPhysFrag (fun a =>
      if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none) =
      fragPtsTo addr .discard bs :=
  groundPhysFragCore_fragPtsTo_discarded addr bs hlen

theorem groundPhysFrag_fragProtNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    groundPhysFrag (fun a => if (a - addr).toNat < len then some .protNone else none) =
      fragProtNone addr len :=
  groundPhysFragCore_fragProtNone addr len hlen

theorem groundPhysFrag_fragLazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    groundPhysFrag (fun a => if (a - addr).toNat < len then some .lazy else none) =
      fragLazyFree addr len :=
  groundPhysFragCore_fragLazyFree addr len hlen

/-! ## World-Level Helpers for Ground Adequacy (Model-Independent) -/

/-- Step-0 world extraction for a ground continuation: from `ownStopAllowed onStop`,
    `UPred.ownM (groundWorld h_frame _)`, postcondition `(∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb')`,
    `⌜sf.status = .Running ∧ sf.pc = pc' ∧ tr.getLast? = some sf⌝`, and `StateInterpTrace box.val tr sf`,
    proves `sf.status = .Running ∧ box.val tr sf`. -/
theorem ground_continuation_extract_raw
    {h_frame : GroundHeap} {hm_frame_ghost : h_frame.GhostValid}
    {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → Iris.UPred WorldUR}
    (hns : ∀ pc' rb', NoStopUPred (R_post pc' rb'))
    {pc' : BitVec 64} {box : DiscreteVal StopPred} {horizon : Option Nat}
    {tr : List State} {sf : State} :
    let onStop : State → Prop := fun st =>
      ∃ h_post : GroundHeap,
        P_reg st.pc (MachineRegs.ofState st) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches st.mem ∧
        GroundHoldsAtRaw st h_post (R_post st.pc (MachineRegs.ofState st))
    iprop((((ownStopAllowed onStop ∗ UPred.ownM (groundWorld h_frame hm_frame_ghost)) ∗
        (∃ rb', ⌜P_reg pc' rb'⌝ ∗ ownFrag (fragRegs rb') ∗ R_post pc' rb')) ∗
        ⌜sf.status = .Running ∧ sf.pc = pc' ∧ tr.getLast? = some sf⌝) ∗
        (StateInterp sf ∗ StopTraceInterpH box.val horizon tr)) ⊢
      (⌜sf.status = .Running ∧ box.val tr sf⌝ : Iris.UPred WorldUR) :=
  ground_continuation_extract_core arm64LinuxCpuView RegWidth (fun st => st.pc) hns

/-- Construct an initial step-0 valid `WorldUR` witnessing `StateInterpTrace` together with the
    frozen pool, entry registers, `P_pre`, `ownStopAllowed onStop`, and `groundWorld h_frame`. -/
theorem ground_initial_sat_raw {s0 : State}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {P_pre : Iris.UPred WorldUR} {onStop : State → Prop}
    (hva : UserVaMapped s0.mem)
    (hsig : SigStateInv s0)
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hpre : GroundHoldsAtRaw s0 h_pre P_pre) :
    ∃ (x0 : WorldUR) (hv0 : ✓{0} x0),
      iprop((StateInterp s0 ∗ StopTraceInterp (fun _ st => onStop st) [s0]) ∗
        ((ownFrag (frozenPoolFrag s0.mem frozenDom) ∗ ownFrag (fragRegs (MachineRegs.ofState s0)) ∗
          P_pre) ∗ (ownStopAllowed onStop ∗ UPred.ownM (groundWorld h_frame (GroundHeap.matches_union_right hd hm).2))))
        0 ⟨x0, hv0⟩ :=
  ground_initial_sat_core arm64LinuxCpuView RegWidth hva hsig hd hm hfrozen hpre

end AtomSep
