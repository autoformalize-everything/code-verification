/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.SimCore
public import ProofLib.VDec.Transfer.Imperative
public import ProofLib.VDec.Extract.MonadicBridge

/-!
# Relational Simulation & Compiler-Optimization Transfer (`VDec.Transfer.Sim`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Re-exports `VDec.Transfer.SimCore` together with ARM64 specializations
  (`MProgRefines`, `MProgSim`, `sim_*`) and end-to-end `AtomSep.AbiCallOk` transfer theorems
  (`liftFnAtom_transfer_monadic_sound`, `liftFnAtom_transfer_monadic_sim_sound`,
  `liftFnAtom_transfer_mprogPure_sound`, `liftFnAtom_transfer_mprogPure_void_sound`).
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VDec.IR VDec.Lift VDec.Extract VDec.High

/-! ## ARM64 Specializations (`arm64VDecWorld`) -/

/-- Weakest residual separation-logic frame under which continuation `k` satisfies `MProgOk` from
    read-write regions `rw` to postcondition `Q`. -/
@[expose] def wpFrame (callees : CalleeEnv) (ro : List SepRegion)
    (tailPost : List Val → SepProp) {β : Type}
    (k : MProg β) (rw : List RWRegion) (Q : β → List RWRegion → SepProp)
    (tailReclaim : Option SepProp := none) : SepProp :=
  ∃ₛ (P' : SepProp), ⌜MProgOk callees ro tailPost k rw P' Q tailReclaim⌝ ∗ P'

theorem wpFrameW_arm64_eq (callees : CalleeEnv) (ro : List SepRegion)
    (tailPost : List Val → SepProp) {β : Type}
    (k : MProg β) (rw : List RWRegion) (Q : β → List RWRegion → SepProp)
    (tailReclaim : Option SepProp := none) :
    wpFrameW arm64VDecWorld callees.toW ro tailPost k rw Q tailReclaim =
      wpFrame callees ro tailPost k rw Q tailReclaim := by
  unfold wpFrameW wpFrame
  congr 1; funext P'
  exact congrArg (fun φ => ⌜φ⌝ ∗ P') (propext ⟨mprogOk_ofW, mprogOk_toW⟩)

/-- Unpacking `wpFrame` immediately yields `MProgOk` for the continuation. -/
theorem MProgOk.of_wpFrame {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {β : Type}
    {k : MProg β} {rw : List RWRegion} {Q : β → List RWRegion → SepProp} :
    MProgOk callees ro tailPost k rw (wpFrame callees ro tailPost k rw Q tailReclaim) Q tailReclaim := by
  rw [← wpFrameW_arm64_eq callees ro tailPost k rw Q tailReclaim]
  exact mprogOk_ofW MProgOkW.of_wpFrame

/-- Exact inversion of `MProgOk` on `p.bind f` via `wpFrame`. -/
theorem MProgOk.bind_inv {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {p : MProg α} {f : α → MProg β}
    {rw : List RWRegion} {P : SepProp} {Q : β → List RWRegion → SepProp}
    (hok : MProgOk callees ro tailPost (p.bind f) rw P Q tailReclaim) :
    MProgOk callees ro tailPost p rw P
      (fun a rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗
        wpFrame callees ro tailPost (f a) rw' Q tailReclaim) tailReclaim := by
  have h := MProgOkW.bind_inv (mprogOk_toW hok)
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq, wpFrameW_arm64_eq] at h
  exact mprogOk_ofW h

/-- General repacking bind rule for `MProgOk`: allows `p` to return an arbitrary postcondition `Q1`
    which is repacked via `|==>` into `rwRegionsOwn (rwOf a) ∗ regionsOwn ro ∗ pOf a` before
    continuing with `f a`. -/
theorem MProgOk.bind_repack {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α β : Type}
    {p : MProg α} {f : α → MProg β}
    {rw : List RWRegion} {P : SepProp}
    {Q1 : α → List RWRegion → SepProp} {Q2 : β → List RWRegion → SepProp}
    {rwOf : α → List RWRegion} {pOf : α → SepProp}
    (hp : MProgOk callees ro tailPost p rw P Q1 tailReclaim)
    (hrepack : ∀ a rw', Q1 a rw' ⊢ |==> (rwRegionsOwn (rwOf a) ∗ regionsOwn ro ∗ pOf a))
    (hk : ∀ a, MProgOk callees ro tailPost (f a) (rwOf a) (pOf a) Q2 tailReclaim) :
    MProgOk callees ro tailPost (p.bind f) rw P Q2 tailReclaim :=
  mprogOk_ofW (MProgOkW.bind_repack (mprogOk_toW hp)
    (fun a rw' => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact hrepack a rw')
    (fun a => mprogOk_toW (hk a)))

/-- Any `MProgOk` derivation on a read from a read-only region `ro` (`readMemRegions ... = some bs`)
    eliminates the read directly to `k bs` (using `ptsTo_agree` if `rw` ever shadowed `addr`). -/
theorem MProgOk.readMem_ro_elim {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp} {α : Type}
    {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {bs : List (BitVec 8)}
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hok : MProgOk callees ro tailPost (.readMem addr w k) rw P Q tailReclaim) :
    MProgOk callees ro tailPost (k bs) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.readMem_ro_elim hro (mprogOk_toW hok))

/-- Specification-preserving refinement between two `MProg` computations: every `MProgOk` proof for
    `pSrc` transfers directly to `pBin` for any tail-call postcondition, tail-reclaim resource,
    state, frame, and postcondition. -/
@[expose] def MProgRefines {α : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (pSrc pBin : MProg α) : Prop :=
  ∀ (tailPost : List Val → SepProp) (rw : List RWRegion) (P : SepProp)
    (Q : α → List RWRegion → SepProp) {tailReclaim : Option SepProp},
    MProgOk callees ro tailPost pSrc rw P Q tailReclaim →
    MProgOk callees ro tailPost pBin rw P Q tailReclaim

/-- Relational simulation between two `MProg` computations whose read-write region lists are linked
    by an arbitrary binary relation `R : List RWRegion → List RWRegion → Prop` (allowing dead or
    scratch regions, differing stack-alloca layouts, or hoisted temporaries). -/
@[expose] def MProgSim {α : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (R : List RWRegion → List RWRegion → Prop) (pSrc pBin : MProg α) : Prop :=
  ∀ (tailPost : List Val → SepProp) (rwSrc rwBin : List RWRegion) (P : SepProp)
    (Q : α → List RWRegion → SepProp) {tailReclaim : Option SepProp},
    R rwSrc rwBin →
    MProgOk callees ro tailPost pSrc rwSrc P
      (fun a rwSrc' => rwRegionsOwn rwSrc' ∗ regionsOwn ro ∗ Q a rwSrc') tailReclaim →
    MProgOk callees ro tailPost pBin rwBin P
      (fun a rwBin' => rwRegionsOwn rwBin' ∗ regionsOwn ro ∗
        ∃ₛ rwSrc', ⌜R rwSrc' rwBin'⌝ ∗ Q a rwSrc') tailReclaim

/-- A region relation `R rwSrc rwBin` is frame-preserving when `rwRegionsOwn rwBin` decomposes into
    `rwRegionsOwn rwSrc ∗ F` for a residual scratch frame `F` together with a recombination map
    `recombine : List RWRegion → List RWRegion` preserving `R` and recombining `rwRegionsOwn rwSrc'
    ∗ F` into `rwRegionsOwn (recombine rwSrc')`. -/
structure RegionRelFrame (R : List RWRegion → List RWRegion → Prop) : Prop where
  decompose : ∀ rwSrc rwBin, R rwSrc rwBin →
    ∃ (F : SepProp) (recombine : List RWRegion → List RWRegion),
      (rwRegionsOwn rwBin ⊢ rwRegionsOwn rwSrc ∗ F) ∧
      (∀ rwSrc', R rwSrc' (recombine rwSrc') ∧
        (rwRegionsOwn rwSrc' ∗ F ⊢ rwRegionsOwn (recombine rwSrc')))

/-- Lift ARM64 `MProgRefines` to `MProgRefinesW arm64VDecWorld`. -/
theorem mprogRefines_toW {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {pSrc pBin : MProg α} (h : MProgRefines callees ro pSrc pBin) :
    MProgRefinesW arm64VDecWorld callees.toW ro pSrc pBin :=
  fun tailPost rw P Q _ hsrc => mprogOk_toW (h tailPost rw P Q (mprogOk_ofW hsrc))

/-- Lower `MProgRefinesW arm64VDecWorld` to ARM64 `MProgRefines`. -/
theorem mprogRefines_ofW {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {pSrc pBin : MProg α} (h : MProgRefinesW arm64VDecWorld callees.toW ro pSrc pBin) :
    MProgRefines callees ro pSrc pBin :=
  fun tailPost rw P Q _ hsrc => mprogOk_ofW (h tailPost rw P Q (mprogOk_toW hsrc))

/-- Lift ARM64 `MProgSim` to `MProgSimW arm64VDecWorld`. -/
theorem mprogSim_toW {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R : List RWRegion → List RWRegion → Prop} {pSrc pBin : MProg α}
    (h : MProgSim callees ro R pSrc pBin) :
    MProgSimW arm64VDecWorld callees.toW ro R pSrc pBin := by
  intro tailPost rwSrc rwBin P Q _ hR hsrc
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hsrc ⊢
  exact mprogOk_toW (h tailPost rwSrc rwBin P Q hR (mprogOk_ofW hsrc))

/-- Lower `MProgSimW arm64VDecWorld` to ARM64 `MProgSim`. -/
theorem mprogSim_ofW {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R : List RWRegion → List RWRegion → Prop} {pSrc pBin : MProg α}
    (h : MProgSimW arm64VDecWorld callees.toW ro R pSrc pBin) :
    MProgSim callees ro R pSrc pBin := by
  intro tailPost rwSrc rwBin P Q _ hR hsrc
  have hbin := h tailPost rwSrc rwBin P Q hR (by
    simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
    exact mprogOk_toW hsrc)
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hbin
  exact mprogOk_ofW hbin

/-- Lift ARM64 `RegionRelFrame` to `RegionRelFrameW arm64VDecWorld`. -/
theorem regionRelFrame_toW {R : List RWRegion → List RWRegion → Prop}
    (h : RegionRelFrame R) : RegionRelFrameW arm64VDecWorld R :=
  ⟨fun rwSrc rwBin hR => by
    obtain ⟨F, rec_, hsplit, hrec⟩ := h.decompose rwSrc rwBin hR
    refine ⟨F, rec_, ?_, fun rwSrc' => ⟨(hrec rwSrc').1, ?_⟩⟩
    · simp only [rwRegionsOwnW_arm64_eq]; exact hsplit
    · simp only [rwRegionsOwnW_arm64_eq]; exact (hrec rwSrc').2⟩

/-- Lower `RegionRelFrameW arm64VDecWorld` to ARM64 `RegionRelFrame`. -/
theorem regionRelFrame_ofW {R : List RWRegion → List RWRegion → Prop}
    (h : RegionRelFrameW arm64VDecWorld R) : RegionRelFrame R :=
  ⟨fun rwSrc rwBin hR => by
    obtain ⟨F, rec_, hsplit, hrec⟩ := h.decompose rwSrc rwBin hR
    refine ⟨F, rec_, ?_, fun rwSrc' => ⟨(hrec rwSrc').1, ?_⟩⟩
    · simp only [rwRegionsOwnW_arm64_eq] at hsplit; exact hsplit
    · have h2 := (hrec rwSrc').2
      simp only [rwRegionsOwnW_arm64_eq] at h2; exact h2⟩

/-- Equality on `List RWRegion` is trivially frame-preserving. -/
theorem RegionRelFrame.eq : RegionRelFrame (Eq : List RWRegion → List RWRegion → Prop) :=
  regionRelFrame_ofW (RegionRelFrameW.eq arm64VDecWorld)

/-- Appending any extra scratch prefix satisfying `InvExtra` is frame-preserving. -/
theorem RegionRelFrame.prefixRel (InvExtra : List RWRegion → Prop) :
    RegionRelFrame (fun rwSrc rwBin => ∃ rwExtra, rwBin = rwExtra ++ rwSrc ∧ InvExtra rwExtra) :=
  regionRelFrame_ofW (RegionRelFrameW.prefixRel arm64VDecWorld InvExtra)

/-- Leading escaped stack `alloca` regions (`AllocaRegionsMatch ab allocas rwBin ∧ rwBin.drop ...`)
    form a frame-preserving region relation. -/
theorem RegionRelFrame.allocaPrefix (ab : AllocaId → BitVec 64) (allocas : List Nat) :
    RegionRelFrame (fun rwSrc rwBin =>
      AllocaRegionsMatch ab allocas rwBin ∧ rwBin.drop allocas.length = rwSrc) :=
  regionRelFrame_ofW (RegionRelFrameW.allocaPrefix arm64VDecWorld ab allocas)

theorem MProgRefines.refl {α : Type} (callees : CalleeEnv) (ro : List SepRegion) (p : MProg α) :
    MProgRefines callees ro p p :=
  mprogRefines_ofW (MProgRefinesW.refl arm64VDecWorld callees.toW ro p)

theorem MProgRefines.of_eq {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {pSrc pBin : MProg α} (h : pSrc = pBin) :
    MProgRefines callees ro pSrc pBin :=
  mprogRefines_ofW (MProgRefinesW.of_eq h)

theorem MProgRefines.trans {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {p1 p2 p3 : MProg α}
    (h12 : MProgRefines callees ro p1 p2)
    (h23 : MProgRefines callees ro p2 p3) :
    MProgRefines callees ro p1 p3 :=
  mprogRefines_ofW (MProgRefinesW.trans (mprogRefines_toW h12) (mprogRefines_toW h23))

theorem MProgRefines.bind {α β : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {pSrc pBin : MProg α} {fSrc fBin : α → MProg β}
    (hp : MProgRefines callees ro pSrc pBin)
    (hf : ∀ a, MProgRefines callees ro (fSrc a) (fBin a)) :
    MProgRefines callees ro (pSrc.bind fSrc) (pBin.bind fBin) :=
  mprogRefines_ofW (MProgRefinesW.bind (mprogRefines_toW hp) (fun a => mprogRefines_toW (hf a)))

theorem MProgRefines.ite {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {c : Bool} {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c = true → MProgRefines callees ro pSrc1 pBin1)
    (hf : c = false → MProgRefines callees ro pSrc2 pBin2) :
    MProgRefines callees ro (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) :=
  mprogRefines_ofW (MProgRefinesW.ite (fun h => mprogRefines_toW (ht h))
    (fun h => mprogRefines_toW (hf h)))

theorem MProgRefines.ite_prop {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {c : Prop} [Decidable c] {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c → MProgRefines callees ro pSrc1 pBin1)
    (hf : ¬ c → MProgRefines callees ro pSrc2 pBin2) :
    MProgRefines callees ro (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) :=
  mprogRefines_ofW (MProgRefinesW.ite_prop (fun h => mprogRefines_toW (ht h))
    (fun h => mprogRefines_toW (hf h)))

/-- Nondeterministic `undef64` continuation congruence for `MProgRefines`. -/
theorem sim_undef64_congr {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {kSrc kBin : BitVec 64 → MProg α}
    (hk : ∀ v, MProgRefines callees ro (kSrc v) (kBin v)) :
    MProgRefines callees ro (.undef64 kSrc) (.undef64 kBin) :=
  mprogRefines_ofW (sim_undef64_congrW (fun v => mprogRefines_toW (hk v)))

/-- Call-continuation congruence for `MProgRefines`. -/
theorem sim_call_congr {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {sym : SymId} {args : List Val} {rc : Nat} {kSrc kBin : List Val → MProg α}
    (hk : ∀ rv, MProgRefines callees ro (kSrc rv) (kBin rv)) :
    MProgRefines callees ro (.call sym args rc kSrc) (.call sym args rc kBin) :=
  mprogRefines_ofW (sim_call_congrW (fun rv => mprogRefines_toW (hk rv)))

/-- Indirect-call continuation congruence for `MProgRefines`. -/
theorem sim_callIndirect_congr {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {target : BitVec 64} {args : List Val} {rc : Nat} {kSrc kBin : List Val → MProg α}
    (hk : ∀ rv, MProgRefines callees ro (kSrc rv) (kBin rv)) :
    MProgRefines callees ro (.callIndirect target args rc kSrc)
      (.callIndirect target args rc kBin) :=
  mprogRefines_ofW (sim_callIndirect_congrW (fun rv => mprogRefines_toW (hk rv)))

/-- Indirect `x8`-`sret` call continuation congruence for `MProgRefines`. -/
theorem sim_callIndirectSret_congr {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {target : BitVec 64} {args : List Val} {rc : Nat} {kSrc kBin : List Val → MProg α}
    (hk : ∀ rv, MProgRefines callees ro (kSrc rv) (kBin rv)) :
    MProgRefines callees ro (.callIndirectSret target args rc kSrc)
      (.callIndirectSret target args rc kBin) :=
  mprogRefines_ofW (sim_callIndirectSret_congrW (fun rv => mprogRefines_toW (hk rv)))

/-- Lift any `MProgRefines` into `MProgSim` over `Eq`. -/
theorem MProgRefines.to_sim {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {pSrc pBin : MProg α} (href : MProgRefines callees ro pSrc pBin) :
    MProgSim callees ro Eq pSrc pBin :=
  mprogSim_ofW (MProgRefinesW.to_sim (mprogRefines_toW href))

/-- Reflexivity of `MProgSim` on `Eq`. -/
theorem MProgSim.refl {α : Type} (callees : CalleeEnv) (ro : List SepRegion) (p : MProg α) :
    MProgSim callees ro Eq p p :=
  mprogSim_ofW (MProgSimW.refl arm64VDecWorld callees.toW ro p)

/-- Return reflexivity of `MProgSim` for any frame-preserving region relation `R`. -/
theorem MProgSim.ret_refl {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrame R) (a : α) :
    MProgSim callees ro R (.ret a) (.ret a) :=
  mprogSim_ofW (MProgSimW.ret_refl (regionRelFrame_toW hRF) a)

/-- Relational composition of two `MProgSim` simulations. -/
theorem MProgSim.comp {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R1 R2 : List RWRegion → List RWRegion → Prop} {p1 p2 p3 : MProg α}
    (h12 : MProgSim callees ro R1 p1 p2)
    (h23 : MProgSim callees ro R2 p2 p3) :
    MProgSim callees ro (fun rw1 rw3 => ∃ rw2, R1 rw1 rw2 ∧ R2 rw2 rw3) p1 p3 :=
  mprogSim_ofW (MProgSimW.comp (mprogSim_toW h12) (mprogSim_toW h23))

/-- Transitivity of `MProgSim` for any reflexive, transitive relation `R`. -/
theorem MProgSim.trans {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R : List RWRegion → List RWRegion → Prop} {p1 p2 p3 : MProg α}
    (hRrefl : ∀ a, R a a)
    (hRtrans : ∀ a b c, R a b → R b c → R a c)
    (h12 : MProgSim callees ro R p1 p2)
    (h23 : MProgSim callees ro R p2 p3) :
    MProgSim callees ro R p1 p3 :=
  mprogSim_ofW (MProgSimW.trans hRrefl hRtrans (mprogSim_toW h12) (mprogSim_toW h23))

/-- Sequential bind congruence for `MProgSim` (holds for any relation `R`). -/
theorem MProgSim.bind {α β : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R : List RWRegion → List RWRegion → Prop}
    {pSrc pBin : MProg α} {fSrc fBin : α → MProg β}
    (hp : MProgSim callees ro R pSrc pBin)
    (hf : ∀ a, MProgSim callees ro R (fSrc a) (fBin a)) :
    MProgSim callees ro R (pSrc.bind fSrc) (pBin.bind fBin) :=
  mprogSim_ofW (MProgSimW.bind (mprogSim_toW hp) (fun a => mprogSim_toW (hf a)))

theorem MProgSim.ite {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R : List RWRegion → List RWRegion → Prop}
    {c : Bool} {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c = true → MProgSim callees ro R pSrc1 pBin1)
    (hf : c = false → MProgSim callees ro R pSrc2 pBin2) :
    MProgSim callees ro R (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) :=
  mprogSim_ofW (MProgSimW.ite (fun h => mprogSim_toW (ht h)) (fun h => mprogSim_toW (hf h)))

theorem MProgSim.ite_prop {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {R : List RWRegion → List RWRegion → Prop}
    {c : Prop} [Decidable c] {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c → MProgSim callees ro R pSrc1 pBin1)
    (hf : ¬ c → MProgSim callees ro R pSrc2 pBin2) :
    MProgSim callees ro R (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) :=
  mprogSim_ofW (MProgSimW.ite_prop (fun h => mprogSim_toW (ht h)) (fun h => mprogSim_toW (hf h)))

/-- Arbitrary-trip-count lockstep simulation for `whilePureCondM` loops. -/
theorem sim_loop_lockstep {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (cond : σ → Bool) (bodySrc bodyBin : σ → MProg σ)
    (hbody : ∀ s, cond s = true → MProgRefines callees ro (bodySrc s) (bodyBin s)) :
    ∀ (fuel : Nat) (s : σ),
      MProgRefines callees ro (whilePureCondM cond bodySrc fuel s)
        (whilePureCondM cond bodyBin fuel s) :=
  fun fuel s => mprogRefines_ofW (sim_loop_lockstepW arm64VDecWorld callees.toW ro cond
    bodySrc bodyBin (fun t hc => mprogRefines_toW (hbody t hc)) fuel s)

/-- Arbitrary-trip-count lockstep simulation for effectful-condition `whileM` loops. -/
theorem sim_whileM_lockstep {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (condSrc condBin : σ → MProg Bool) (bodySrc bodyBin : σ → MProg σ)
    (hcond : ∀ s, MProgRefines callees ro (condSrc s) (condBin s))
    (hbody : ∀ s, MProgRefines callees ro (bodySrc s) (bodyBin s)) :
    ∀ (fuel : Nat) (s : σ),
      MProgRefines callees ro (whileM condSrc bodySrc fuel s)
        (whileM condBin bodyBin fuel s) :=
  fun fuel s => mprogRefines_ofW (sim_whileM_lockstepW arm64VDecWorld callees.toW ro
    condSrc condBin bodySrc bodyBin
    (fun t => mprogRefines_toW (hcond t)) (fun t => mprogRefines_toW (hbody t)) fuel s)

/-- Arbitrary-trip-count lockstep simulation for `forRangeFromM` under `MProgRefines`. -/
theorem sim_forRangeFromM_lockstep {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (start count : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, start ≤ i → i < start + count →
      MProgRefines callees ro (bodySrc i s) (bodyBin i s)) :
    ∀ s : σ,
      MProgRefines callees ro (forRangeFromM start count bodySrc s)
        (forRangeFromM start count bodyBin s) :=
  fun s => mprogRefines_ofW (sim_forRangeFromM_lockstepW arm64VDecWorld callees.toW ro
    start count bodySrc bodyBin
    (fun i t hlo hhi => mprogRefines_toW (hbody i t hlo hhi)) s)

/-- Arbitrary-trip-count lockstep simulation for `forRangeM` under `MProgRefines`. -/
theorem sim_forRangeM_lockstep {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (n : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, i < n → MProgRefines callees ro (bodySrc i s) (bodyBin i s))
    (s : σ) :
    MProgRefines callees ro (forRangeM n bodySrc s) (forRangeM n bodyBin s) :=
  mprogRefines_ofW (sim_forRangeM_lockstepW arm64VDecWorld callees.toW ro
    n bodySrc bodyBin (fun i t hi => mprogRefines_toW (hbody i t hi)) s)

/-- Arbitrary-trip-count lockstep simulation for `forRangeFromM` under relational `MProgSim`. -/
theorem sim_forRangeFromM_lockstep_rel {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrame R)
    (start count : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, start ≤ i → i < start + count →
      MProgSim callees ro R (bodySrc i s) (bodyBin i s)) :
    ∀ s : σ,
      MProgSim callees ro R (forRangeFromM start count bodySrc s)
        (forRangeFromM start count bodyBin s) :=
  fun s => mprogSim_ofW (sim_forRangeFromM_lockstep_relW arm64VDecWorld callees.toW ro
    (regionRelFrame_toW hRF) start count bodySrc bodyBin
    (fun i t hlo hhi => mprogSim_toW (hbody i t hlo hhi)) s)

/-- Arbitrary-trip-count lockstep simulation for `forRangeM` under relational `MProgSim`. -/
theorem sim_forRangeM_lockstep_rel {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrame R)
    (n : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, i < n → MProgSim callees ro R (bodySrc i s) (bodyBin i s))
    (s : σ) :
    MProgSim callees ro R (forRangeM n bodySrc s) (forRangeM n bodyBin s) :=
  mprogSim_ofW (sim_forRangeM_lockstep_relW arm64VDecWorld callees.toW ro
    (regionRelFrame_toW hRF) n bodySrc bodyBin (fun i t hi => mprogSim_toW (hbody i t hi)) s)

/-- Compiler-optimization transfer for arbitrary-trip-count `k`-way loop unrolling (and SIMD /
    peephole chunk optimization): prove only that each `k`-step chunk `chunkBin q` refines `k`
    scalar steps and `epilogueBin` refines the `n % k` remainder. -/
theorem sim_loop_unroll_k {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (start n k : Nat)
    (bodySrc : Nat → σ → MProg σ)
    (chunkBin : Nat → σ → MProg σ)
    (epilogueBin : σ → MProg σ)
    (hchunk : ∀ q st, q < n / k →
      MProgRefines callees ro (forRangeFromM (start + q * k) k bodySrc st) (chunkBin q st))
    (hepi : ∀ st,
      MProgRefines callees ro
        (forRangeFromM (start + (n / k) * k) (n % k) bodySrc st) (epilogueBin st))
    (s : σ) :
    MProgRefines callees ro
      (forRangeFromM start n bodySrc s)
      ((forRangeM (n / k) chunkBin s).bind epilogueBin) :=
  mprogRefines_ofW (sim_loop_unroll_kW arm64VDecWorld callees.toW ro start n k
    bodySrc chunkBin epilogueBin
    (fun q st hq => mprogRefines_toW (hchunk q st hq))
    (fun st => mprogRefines_toW (hepi st)) s)

/-- Relational (`MProgSim`) variant of `sim_loop_unroll_k` for any frame-preserving relation `R`. -/
theorem sim_loop_unroll_k_rel {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrame R)
    (start n k : Nat)
    (bodySrc : Nat → σ → MProg σ)
    (chunkBin : Nat → σ → MProg σ)
    (epilogueBin : σ → MProg σ)
    (hchunk : ∀ q st, q < n / k →
      MProgSim callees ro R (forRangeFromM (start + q * k) k bodySrc st) (chunkBin q st))
    (hepi : ∀ st,
      MProgSim callees ro R
        (forRangeFromM (start + (n / k) * k) (n % k) bodySrc st) (epilogueBin st))
    (s : σ) :
    MProgSim callees ro R
      (forRangeFromM start n bodySrc s)
      ((forRangeM (n / k) chunkBin s).bind epilogueBin) :=
  mprogSim_ofW (sim_loop_unroll_k_relW arm64VDecWorld callees.toW ro
    (regionRelFrame_toW hRF) start n k bodySrc chunkBin epilogueBin
    (fun q st hq => mprogSim_toW (hchunk q st hq))
    (fun st => mprogSim_toW (hepi st)) s)

/-- Eliminating a redundant read from a read-only region `ro` refines the unhoisted read. -/
theorem sim_readMem_ro_elim {α : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (k : List (BitVec 8) → MProg α)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    MProgRefines callees ro ((MProg.load addr w).bind k) (k bs) :=
  mprogRefines_ofW (sim_readMem_ro_elimW arm64VDecWorld callees.toW ro addr w bs k hro)

/-- Eliminating repeated read-only loads inside `forRangeFromM` once `bs` is known from `ro`. -/
theorem sim_licm_hoist_forRangeFromM_elim {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (start count : Nat) (step : List (BitVec 8) → Nat → σ → MProg σ) (s : σ)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    MProgRefines callees ro
      (forRangeFromM start count (fun i st => (MProg.load addr w).bind (fun v => step v i st)) s)
      (forRangeFromM start count (step bs) s) :=
  mprogRefines_ofW (sim_licm_hoist_forRangeFromM_elimW arm64VDecWorld callees.toW ro
    addr w bs start count step s hro)

/-- Unconditional `MProgRefines` LICM hoisting rule for a non-empty `forRangeFromM` loop
    (`0 < count`): hoisting a read-only `MProg.load addr w` before the loop refines re-reading
    `addr` on every iteration, even across arbitrary callee invocations inside the loop body. -/
theorem sim_licm_hoist {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (start count : Nat) (hpos : 0 < count)
    (step : List (BitVec 8) → Nat → σ → MProg σ) (s : σ)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    MProgRefines callees ro
      (forRangeFromM start count (fun i st => (MProg.load addr w).bind (fun v => step v i st)) s)
      ((MProg.load addr w).bind (fun v => forRangeFromM start count (step v) s)) :=
  mprogRefines_ofW (sim_licm_hoistW arm64VDecWorld callees.toW ro
    addr w bs start count hpos step s hro)

/-- Hoisting a read-only `MProg.load addr w` before an arbitrary `forRangeFromM` loop (including
    `count = 0`) whenever `addr` is readable on entry (`readStateMem ... = some bs`). -/
theorem MProgOk.licm_hoist_forRangeFromM {σ : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    {start count : Nat} {step : List (BitVec 8) → Nat → σ → MProg σ} {s : σ}
    {rw : List RWRegion} {P : SepProp} {Q : σ → List RWRegion → SepProp}
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs)
    (hsrc : MProgOk callees ro tailPost
      (forRangeFromM start count (fun i st => (MProg.load addr w).bind (fun v => step v i st)) s)
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost
      ((MProg.load addr w).bind (fun v => forRangeFromM start count (step v) s)) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.licm_hoist_forRangeFromM hro hread (mprogOk_toW hsrc))

/-- Eliminating repeated read-only loads inside a `whilePureCondM` loop. -/
theorem sim_licm_hoist_whilePureCondM_elim {σ : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (cond : σ → Bool) (step : List (BitVec 8) → σ → MProg σ)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (fuel : Nat) (s : σ) :
    MProgRefines callees ro
      (whilePureCondM cond (fun st => (MProg.load addr w).bind (fun v => step v st)) fuel s)
      (whilePureCondM cond (step bs) fuel s) :=
  mprogRefines_ofW (sim_licm_hoist_whilePureCondM_elimW arm64VDecWorld callees.toW ro
    addr w bs cond step hro fuel s)

/-- Hoisting a read-only `MProg.load addr w` before a `whilePureCondM` loop whenever `addr` is
    readable on entry (`readStateMem ... = some bs`). -/
theorem MProgOk.licm_hoist_whilePureCondM {σ : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    {cond : σ → Bool} {step : List (BitVec 8) → σ → MProg σ} {fuel : Nat} {s : σ}
    {rw : List RWRegion} {P : SepProp} {Q : σ → List RWRegion → SepProp}
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs)
    (hsrc : MProgOk callees ro tailPost
      (whilePureCondM cond (fun st => (MProg.load addr w).bind (fun v => step v st)) fuel s)
      rw P Q tailReclaim) :
    MProgOk callees ro tailPost
      ((MProg.load addr w).bind (fun v => whilePureCondM cond (step v) fuel s)) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.licm_hoist_whilePureCondM hro hread (mprogOk_toW hsrc))

/-- Hoisting a load from an unmodified `rw` (or `ro`) region before `forRangeFromM`: if `Inv`
    maintains `readStateMem (sepRegionsToMem ro) rw addr w = some bs` across every step of
    `step bs`, then the hoisted loop satisfies the same Hoare invariant as the unhoisted loop. -/
theorem MProgOk.licm_hoist_rw_forRangeFromM {σ : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    {start count : Nat} {step : List (BitVec 8) → Nat → σ → MProg σ}
    (Inv : Nat → σ → List RWRegion → SepProp)
    {s : σ} {rw : List RWRegion}
    (hread0 : readStateMem (sepRegionsToMem ro) rw addr w = some bs)
    (hstep : ∀ i st rw0, start ≤ i → i < start + count →
      readStateMem (sepRegionsToMem ro) rw0 addr w = some bs →
      MProgOk callees ro tailPost (step bs i st) rw0 (Inv i st rw0)
        (fun st' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗
          ⌜readStateMem (sepRegionsToMem ro) rw' addr w = some bs⌝ ∗ Inv (i + 1) st' rw')) :
    MProgOk callees ro tailPost
      ((MProg.load addr w).bind (fun v => forRangeFromM start count (step v) s)) rw (Inv start s rw)
      (fun s' rw' => rwRegionsOwn rw' ∗ regionsOwn ro ∗ Inv (start + count) s' rw') := by
  have h := MProgOkW.licm_hoist_rw_forRangeFromM (W := arm64VDecWorld) (callees := callees.toW)
    (ro := ro) (tailPost := tailPost) (s := s) Inv hread0
    (fun i st rw0 hlo hhi hr => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact mprogOk_toW (hstep i st rw0 hlo hhi hr))
  simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at h
  exact mprogOk_ofW h

/-- Direct `MProgOk` callee-inlining rule: replaces a call to `spec` with an inlined `bodyInlined`
    satisfying `spec` (with no tail calls) and repacks `spec.post args rv ∗ R` into the caller's
    post-call regions `rwOf rv` and residual frame `pOf rv`. -/
theorem MProgOk.inline_callee {α : Type} {callees : CalleeEnv} {ro : List SepRegion}
    {tailPost : List Val → SepProp} {tailReclaim : Option SepProp}
    {args : List Val} {rc : Nat} {bodyInlined : MProg (List Val)} {k : List Val → MProg α}
    {rw : List RWRegion} {P : SepProp} {Q : α → List RWRegion → SepProp}
    {spec : IRCallSpec} {R : SepProp}
    {rwOf : List Val → List RWRegion} {pOf : List Val → SepProp}
    (hbody : MProgOk callees ro (fun _ => ⌜False⌝) bodyInlined rw P
      (fun rv _ => ⌜rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x⌝ ∗
        spec.post args rv ∗ R) (some ⌜False⌝))
    (hpost : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      spec.post args rv ∗ R ⊢ |==> (rwRegionsOwn (rwOf rv) ∗ regionsOwn ro ∗ pOf rv))
    (hk : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      MProgOk callees ro tailPost (k rv) (rwOf rv) (pOf rv) Q tailReclaim) :
    MProgOk callees ro tailPost (bodyInlined.bind k) rw P Q tailReclaim :=
  mprogOk_ofW (MProgOkW.inline_callee (W := arm64VDecWorld) (callees := callees.toW)
    (spec := spec.toW) (R := R) (rwOf := rwOf) (pOf := pOf)
    (mprogOk_toW hbody)
    (fun rv hlen hi64 => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact hpost rv hlen hi64)
    (fun rv hlen hi64 => mprogOk_toW (hk rv hlen hi64)))

/-- Callee inlining / monomorphization refinement rule: if `bodyInlined` implements every `spec`
    registered for `sym` in `callees`, then `bodyInlined.bind k` refines `.call sym args rc k`. -/
theorem sim_inline_callee {α : Type} (callees : CalleeEnv) (ro : List SepRegion)
    (sym : SymId) (args : List Val) (rc : Nat)
    (bodyInlined : MProg (List Val)) (k : List Val → MProg α)
    (hbody : ∀ (spec : IRCallSpec) (rw : List RWRegion) (P R : SepProp),
      callees.hasCall sym spec →
      (rwRegionsOwn rw ∗ regionsOwn ro ∗ P ⊢ |==> (spec.pre args ∗ R)) →
      MProgOk callees ro (fun _ => ⌜False⌝) bodyInlined rw P
        (fun rv _ => ⌜rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x⌝ ∗
          spec.post args rv ∗ R) (some ⌜False⌝)) :
    MProgRefines callees ro (.call sym args rc k) (bodyInlined.bind k) :=
  mprogRefines_ofW (sim_inline_calleeW arm64VDecWorld callees.toW ro sym args rc bodyInlined k
    (fun spec rw P R hcall hpre => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq] at hpre
      exact mprogOk_toW (hbody spec.ofW rw P R hcall hpre)))

/-! ## End-to-End `AtomSep.AbiCallOk` Transfer Theorems -/

/-- End-to-end `CodeAtom` → `AtomSep.AbiCallOk` transfer via `MProgRefines`: verify a clean
    high-level `srcProg` ONCE via `MProgOk`, prove `MProgRefines` from `srcProg` to
    `evalMonadicFuel fn ...`, and immediately obtain `AtomSep.AbiCallOk` for the compiled binary. -/
theorem liftFnAtom_transfer_monadic_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → (AllocaId → BitVec 64) → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb) ∗ frameIn rb))
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgOk callees (roOf rb)
        (allocaTailPost ab fn.allocas
          (abiCallPost abiSpec (readCallArgVals rb argCount) retCount))
        (srcProg rb ab)
        (allocasToRWRegions ab fn.allocas 0 ++ rwIn rb)
        (frameIn rb)
        (fun rv _ => abiCallPost abiSpec (readCallArgVals rb argCount) retCount rv ∗
          allocasUninit ab fn.allocas 0)
        (allocaTailReclaim ab fn.allocas))
    (href : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgRefines callees (roOf rb)
        (srcProg rb ab)
        (evalMonadicFuel fn callees.symAddr ab (fuelOf rb) fn.entry
          (readCallArgVals rb argCount)))
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec :=
  liftFnAtom_monadic_sound atom m hints fn callees abiSpec argCount retCount
    roOf rwIn frameIn fuelOf
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre
    (fun rb ab => href rb ab _ _ _ _ (hsrc rb ab))
    harg hret hcallAddr

/-- End-to-end `CodeAtom` → `AtomSep.AbiCallOk` transfer via relational `MProgSim`: allows the
    clean high-level `srcProg` to run on `rwIn rb` with ZERO stack-alloca regions while the
    compiled binary `fn` runs on `allocasToRWRegions ab fn.allocas 0 ++ rwIn rb`, automatically
    reclaiming `fn.allocas` on exit via `AllocaRegionsMatch_reclaim`. -/
theorem liftFnAtom_transfer_monadic_sim_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (callees : CalleeEnv) (abiSpec : AbiSpec)
    (argCount retCount : Nat) {entryBin : FnBlockInHint}
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (frameIn : MachineRegs → SepProp)
    (postFrame : MachineRegs → List Val → List RWRegion → SepProp)
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs retCount)
    (hstack : abiSpec.stackNeed = hints.layout.frameSize + hints.layout.maxCalleeStack := by first | (dsimp only; omega) | decide | rfl)
    (honly : OnlyArgsRets argCount retCount abiSpec)
    (hcallees : CalleeAbiEnv onExit atom pl ctx hints.layout.maxCalleeStack m.symSigs callees m.sretSyms .sysv m.symSimdSigs)
    (hpre : ∀ rb : MachineRegs,
      abiSpec.pre rb ⊢ |==> (rwRegionsOwn (rwIn rb) ∗ regionsOwn (roOf rb) ∗ frameIn rb))
    (hsrc : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgOk callees (roOf rb)
        (allocaTailPost ab fn.allocas
          (abiCallPost abiSpec (readCallArgVals rb argCount) retCount))
        (srcProg rb) (rwIn rb) (frameIn rb)
        (fun rv rwSrc' => rwRegionsOwn rwSrc' ∗ regionsOwn (roOf rb) ∗ postFrame rb rv rwSrc')
        (allocaTailReclaim ab fn.allocas))
    (hpost : ∀ (rb : MachineRegs) (rv : List Val) (rwSrc' : List RWRegion),
      rwRegionsOwn rwSrc' ∗ regionsOwn (roOf rb) ∗ postFrame rb rv rwSrc' ⊢
        |==> abiCallPost abiSpec (readCallArgVals rb argCount) retCount rv)
    (hsim : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64),
      MProgSim callees (roOf rb)
        (fun rwSrc rwBin =>
          AllocaRegionsMatch ab fn.allocas rwBin ∧ rwBin.drop fn.allocas.length = rwSrc)
        (srcProg rb)
        (evalMonadicFuel fn callees.symAddr ab (fuelOf rb) fn.entry
          (readCallArgVals rb argCount)))
    (harg : argCount ≤ 8 := by decide)
    (hret : retCount ≤ 2 := by decide)
    (hcallAddr : CalleeAddrOk onExit ctx hints.layout.maxCalleeStack callees.hasCallAddr :=
      by intro _ _ _ _ h; exact False.elim h) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx abiSpec := by
  refine liftFnAtom_monadic_sound atom m hints fn callees abiSpec argCount retCount
    roOf rwIn frameIn fuelOf
    hctx hdec hall64 hentryBin hlocs hrets hstack honly hcallees hpre ?_ harg hret hcallAddr
  intro rb ab
  have hW := MProgSimW.to_alloca_mprogOkW (W := arm64VDecWorld) (callees := callees.toW)
    (ro := roOf rb)
    (tailPost := allocaTailPost ab fn.allocas
      (abiCallPost abiSpec (readCallArgVals rb argCount) retCount))
    (tailReclaim := allocaTailReclaim ab fn.allocas)
    (ab := ab) (allocas := fn.allocas)
    (postFrame := postFrame rb)
    (post := abiCallPost abiSpec (readCallArgVals rb argCount) retCount)
    (by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact mprogOk_toW (hsrc rb ab))
    (fun rv rwSrc' => by
      simp only [rwRegionsOwnW_arm64_eq, regionsOwnW_arm64_eq]
      exact hpost rb rv rwSrc')
    (mprogSim_toW (hsim rb ab))
  simp only [allocasUninitW_arm64_eq] at hW
  exact mprogOk_ofW hW

/-- End-to-end `CodeAtom` → `AtomSep.AbiCallOk` transfer for call-free (`retCount = 1`,
    `stateAbiSpec`) functions with arbitrary escaped stack `fn.allocas` via `MProgPureRefines`. -/
theorem liftFnAtom_transfer_mprogPure_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (argCount : Nat) {entryBin : FnBlockInHint}
    (preP : MachineRegs → Prop)
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (retFn : MachineRegs → BitVec 64)
    (rwOut : MachineRegs → List RWRegion)
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs 1)
    (honly : OnlyArgsRets argCount 1
      (stateAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf rwIn retFn rwOut))
    (hsrc : ∀ rb : MachineRegs, preP rb →
      evalMProgPure (sepRegionsToMem (roOf rb)) (srcProg rb) (rwIn rb) =
        some ([.i64 (retFn rb)], rwOut rb))
    (href : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), preP rb →
      MProgPureRefines (sepRegionsToMem (roOf rb))
        (allocasToRWRegions ab fn.allocas 0)
        (srcProg rb)
        (evalMonadicFuel fn (symAddrOfSigs pl m.symSigs) ab (fuelOf rb) fn.entry
          (readCallArgVals rb argCount)))
    (harg : argCount ≤ 8 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stateAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf rwIn retFn rwOut) := by
  refine liftFnAtom_mprogPure_sound atom m hints fn argCount preP roOf rwIn retFn rwOut fuelOf
    hctx hdec hall64 hentryBin hlocs hrets honly ?_ harg
  intro rb ab hpre
  obtain ⟨rwAllOut, heval, hdrop⟩ := href rb ab hpre (rwIn rb) [.i64 (retFn rb)] (rwOut rb) (hsrc rb hpre)
  rw [allocasToRWRegions_length] at hdrop
  exact ⟨rwAllOut, heval, hdrop⟩

/-- End-to-end `CodeAtom` → `AtomSep.AbiCallOk` transfer for call-free void (`retCount = 0`,
    `stateVoidAbiSpec`) functions with arbitrary escaped stack `fn.allocas` via `MProgPureRefines`. -/
theorem liftFnAtom_transfer_mprogPure_void_sound
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (atom : CodeAtom) (m : FnMachCFG) (hints : FnHints) (fn : IRFn)
    (argCount : Nat) {entryBin : FnBlockInHint}
    (preP : MachineRegs → Prop)
    (roOf : MachineRegs → List SepRegion)
    (rwIn : MachineRegs → List RWRegion)
    (rwOut : MachineRegs → List RWRegion)
    (fuelOf : MachineRegs → Nat)
    (srcProg : MachineRegs → MProg (List Val))
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hdec : checkFnDecompiled atom m hints fn = true)
    (hall64 : hints.allBlockIn64 = true)
    (hentryBin : hints.blockIns[m.entry]? = some entryBin)
    (hlocs : entryBin.ssaLocs = abiEntryLocs argCount)
    (hrets : hints.retRegs = abiRetRegs 0)
    (honly : OnlyArgsRets argCount 0
      (stateVoidAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf rwIn rwOut))
    (hsrc : ∀ rb : MachineRegs, preP rb →
      evalMProgPure (sepRegionsToMem (roOf rb)) (srcProg rb) (rwIn rb) =
        some ([], rwOut rb))
    (href : ∀ (rb : MachineRegs) (ab : AllocaId → BitVec 64), preP rb →
      MProgPureRefines (sepRegionsToMem (roOf rb))
        (allocasToRWRegions ab fn.allocas 0)
        (srcProg rb)
        (evalMonadicFuel fn (symAddrOfSigs pl m.symSigs) ab (fuelOf rb) fn.entry
          (readCallArgVals rb argCount)))
    (harg : argCount ≤ 8 := by decide) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (stateVoidAbiSpec (hints.layout.frameSize + hints.layout.maxCalleeStack)
        preP roOf rwIn rwOut) := by
  refine liftFnAtom_mprogPure_void_sound atom m hints fn argCount preP roOf rwIn rwOut fuelOf
    hctx hdec hall64 hentryBin hlocs hrets honly ?_ harg
  intro rb ab hpre
  obtain ⟨rwAllOut, heval, hdrop⟩ := href rb ab hpre (rwIn rb) [] (rwOut rb) (hsrc rb hpre)
  rw [allocasToRWRegions_length] at hdrop
  exact ⟨rwAllOut, heval, hdrop⟩

end VDec.Transfer
