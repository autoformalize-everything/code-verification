/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.SimCore
public import ProofLib.VDec.High.FuseCore

/-!
# Architecture-Neutral Automated Equivalence Prover (`VDec.Transfer.AutoEquivCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `VDec.Transfer.AutoEquiv` (zero `AtomSep`/`SepProp`
  imports): provides `MProgRefinesW` / `MProgSimW` normalization and atomic/memory/call congruence
  combinators, `MProgPureRefines` combinators, extensible automated equivalence tactics
  (`vdec_tv_pure`, `vdec_tv_pure_with`, `vdec_tv_mprog`), and structured loop / fuel-monotonicity /
  `k`-way unrolling / unconditional read-only LICM / callee-inlining auto-combinators over any
  `W : VDecWorld`.
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open AsmCore VDec.IR VDec.Extract VDec.High

/-! ## 1. Core Monadic Congruence, Failure, & Normalization Combinators (`VDecWorld`) -/

/-- Lift an exact program equality into `MProgSimW` over `Eq`. -/
theorem MProgSimW.of_eq {W : VDecWorld} {α : Type} {callees : CalleeEnvW W} {ro : List SepRegion}
    {pSrc pBin : MProg α} (h : pSrc = pBin) :
    MProgSimW W callees ro Eq pSrc pBin :=
  h ▸ MProgSimW.refl W callees ro pSrc

/-- Rewrite the source program of an `MProgRefinesW` goal along an equality. -/
theorem MProgRefinesW.of_eq_left {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc₁ pSrc₂ pBin : MProg α} (h : pSrc₁ = pSrc₂)
    (href : MProgRefinesW W callees ro pSrc₂ pBin) :
    MProgRefinesW W callees ro pSrc₁ pBin :=
  h ▸ href

/-- Rewrite the target program of an `MProgRefinesW` goal along an equality. -/
theorem MProgRefinesW.of_eq_right {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc pBin₁ pBin₂ : MProg α} (h : pBin₁ = pBin₂)
    (href : MProgRefinesW W callees ro pSrc pBin₁) :
    MProgRefinesW W callees ro pSrc pBin₂ :=
  h ▸ href

/-- Rewrite the source program of an `MProgSimW` goal along an equality. -/
theorem MProgSimW.of_eq_left {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    {pSrc₁ pSrc₂ pBin : MProg α} (h : pSrc₁ = pSrc₂)
    (hsim : MProgSimW W callees ro R pSrc₂ pBin) :
    MProgSimW W callees ro R pSrc₁ pBin :=
  h ▸ hsim

/-- Rewrite the target program of an `MProgSimW` goal along an equality. -/
theorem MProgSimW.of_eq_right {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    {pSrc pBin₁ pBin₂ : MProg α} (h : pBin₁ = pBin₂)
    (hsim : MProgSimW W callees ro R pSrc pBin₁) :
    MProgSimW W callees ro R pSrc pBin₂ :=
  h ▸ hsim

/-- Pure return congruence for `MProgRefinesW`. -/
theorem MProgRefinesW.of_pure_ret {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {a b : α} (h : a = b) :
    MProgRefinesW W callees ro (.ret a) (.ret b) :=
  h ▸ MProgRefinesW.refl W callees ro (.ret a)

/-- Pure return congruence for `MProgSimW` over any frame-preserving region relation `R`. -/
theorem MProgSimW.of_pure_ret {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    (hRF : RegionRelFrameW W R) {a b : α} (h : a = b) :
    MProgSimW W callees ro R (.ret a) (.ret b) :=
  h ▸ MProgSimW.ret_refl hRF a

private theorem mprogOkW_fail_any_aux {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {m : MProg α} {rw : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost m rw P Q tailReclaim) :
    ∀ (pBin : MProg α), m = .fail → MProgOkW W callees ro tailPost pBin rw P Q tailReclaim := by
  induction hok with
  | bupd hupd _ ih => intro pBin heq; exact MProgOkCoreW.bupd hupd (ih pBin heq)
  | pure_left _ ih => intro pBin heq; exact MProgOkCoreW.pure_left (fun h => ih h pBin heq)
  | exists_left _ ih => intro pBin heq; exact MProgOkCoreW.exists_left (fun x => ih x pBin heq)
  | materialize_uninit addr len _ ih =>
      intro pBin heq; exact MProgOkCoreW.materialize_uninit addr len (fun bs hbs => ih bs hbs pBin heq)
  | _ => intro _ heq; cases heq

/-- Any program refines `.fail` under `MProgRefinesW`. -/
theorem MProgRefinesW.fail_left (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (pBin : MProg α) :
    MProgRefinesW W callees ro .fail pBin :=
  fun _ _ _ _ _ hok => mprogOkW_fail_any_aux hok pBin rfl

private theorem mprogOkW_fail_sim_aux {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {R : List RWRegion → List RWRegion → Prop}
    (hRF : RegionRelFrameW W R)
    {m : MProg α} {rwSrc : List RWRegion} {P : W.Prop_}
    {Q0 : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost m rwSrc P Q0 tailReclaim) :
    ∀ (rwBin : List RWRegion) (Q' : α → List RWRegion → W.Prop_) (pBin : MProg α),
      m = .fail → R rwSrc rwBin → MProgOkW W callees ro tailPost pBin rwBin P Q' tailReclaim := by
  induction hok with
  | bupd hupd _ ih =>
      intro rwBin Q' pBin heq hR
      rcases hRF.decompose _ rwBin hR with ⟨F, recombine, hdec, hrec⟩
      refine MProgOkCoreW.bupd ?_ (ih (recombine _) Q' pBin heq (hrec _).1)
      refine W.entails_trans (W.sepConj_mono_left _ hdec) ?_
      rw [W.sepConj_assoc, W.sepConj_comm F, ← W.sepConj_assoc]
      refine W.entails_trans (W.sepConj_mono_left F hupd) ?_
      refine W.entails_trans (W.bupd_frame_r _ F) (W.bupd_mono ?_)
      rw [W.sepConj_assoc, W.sepConj_comm _ F, ← W.sepConj_assoc]
      exact W.sepConj_mono_left _ (hrec _).2
  | pure_left _ ih =>
      intro rwBin Q' pBin heq hR
      exact MProgOkCoreW.pure_left (fun h => ih h rwBin Q' pBin heq hR)
  | exists_left _ ih =>
      intro rwBin Q' pBin heq hR
      exact MProgOkCoreW.exists_left (fun x => ih x rwBin Q' pBin heq hR)
  | materialize_uninit addr len _ ih =>
      intro rwBin Q' pBin heq hR
      exact MProgOkCoreW.materialize_uninit addr len (fun bs hbs => ih bs hbs rwBin Q' pBin heq hR)
  | _ => intro _ _ _ heq _; cases heq

/-- Any program simulates `.fail` under `MProgSimW` for any frame-preserving relation `R`. -/
theorem MProgSimW.fail_left (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop}
    (hRF : RegionRelFrameW W R) (pBin : MProg α) :
    MProgSimW W callees ro R .fail pBin :=
  fun _ _ rwBin _ _ _ hR hsrc => mprogOkW_fail_sim_aux hRF hsrc rwBin _ pBin rfl hR

/-- Normalize `(.ret a).bind f` on the left of `MProgRefinesW`. -/
theorem MProgRefinesW.ret_bind_left {W : VDecWorld} {α β : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {a : α} {f : α → MProg β} {pBin : MProg β}
    (h : MProgRefinesW W callees ro (f a) pBin) :
    MProgRefinesW W callees ro ((MProg.ret a).bind f) pBin := by
  simpa only [MProg.ret_bind] using h

/-- Normalize `(.ret a).bind f` on the right of `MProgRefinesW`. -/
theorem MProgRefinesW.ret_bind_right {W : VDecWorld} {α β : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc : MProg β} {a : α} {f : α → MProg β}
    (h : MProgRefinesW W callees ro pSrc (f a)) :
    MProgRefinesW W callees ro pSrc ((MProg.ret a).bind f) := by
  simpa only [MProg.ret_bind] using h

/-- Normalize `pSrc.bind .ret` on the left of `MProgRefinesW`. -/
theorem MProgRefinesW.bind_ret_left {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc pBin : MProg α}
    (h : MProgRefinesW W callees ro pSrc pBin) :
    MProgRefinesW W callees ro (pSrc.bind .ret) pBin := by
  simpa only [MProg.bind_ret] using h

/-- Normalize `pBin.bind .ret` on the right of `MProgRefinesW`. -/
theorem MProgRefinesW.bind_ret_right {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc pBin : MProg α}
    (h : MProgRefinesW W callees ro pSrc pBin) :
    MProgRefinesW W callees ro pSrc (pBin.bind .ret) := by
  simpa only [MProg.bind_ret] using h

/-- Reassociate `(p.bind f).bind g` on the left of `MProgRefinesW`. -/
theorem MProgRefinesW.bind_assoc_left {W : VDecWorld} {α β γ : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {p : MProg α} {f : α → MProg β} {g : β → MProg γ} {pBin : MProg γ}
    (h : MProgRefinesW W callees ro (p.bind fun a => (f a).bind g) pBin) :
    MProgRefinesW W callees ro ((p.bind f).bind g) pBin := by
  simpa only [MProg.bind_assoc] using h

/-- Reassociate `(p.bind f).bind g` on the right of `MProgRefinesW`. -/
theorem MProgRefinesW.bind_assoc_right {W : VDecWorld} {α β γ : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc : MProg γ} {p : MProg α} {f : α → MProg β} {g : β → MProg γ}
    (h : MProgRefinesW W callees ro pSrc (p.bind fun a => (f a).bind g)) :
    MProgRefinesW W callees ro pSrc ((p.bind f).bind g) := by
  simpa only [MProg.bind_assoc] using h

/-- Boolean-condition congruence rule for `MProgRefinesW`. -/
theorem MProgRefinesW.ite_congr {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {c₁ c₂ : Bool} {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (hc : c₁ = c₂)
    (ht : c₁ = true → MProgRefinesW W callees ro pSrc1 pBin1)
    (hf : c₁ = false → MProgRefinesW W callees ro pSrc2 pBin2) :
    MProgRefinesW W callees ro (if c₁ then pSrc1 else pSrc2) (if c₂ then pBin1 else pBin2) := by
  subst hc
  exact MProgRefinesW.ite ht hf

/-- Prop-condition congruence rule for `MProgRefinesW`. -/
theorem MProgRefinesW.ite_prop_congr {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂]
    {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (hc : c₁ ↔ c₂)
    (ht : c₁ → MProgRefinesW W callees ro pSrc1 pBin1)
    (hf : ¬ c₁ → MProgRefinesW W callees ro pSrc2 pBin2) :
    MProgRefinesW W callees ro (if c₁ then pSrc1 else pSrc2) (if c₂ then pBin1 else pBin2) := by
  by_cases h1 : c₁
  · have h2 : c₂ := hc.mp h1
    simp only [h1, h2, ↓reduceIte]
    exact ht h1
  · have h2 : ¬ c₂ := fun h => h1 (hc.mpr h)
    simp only [h1, h2, ↓reduceIte]
    exact hf h1

/-- Boolean-condition congruence rule for `MProgSimW`. -/
theorem MProgSimW.ite_congr {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    {c₁ c₂ : Bool} {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (hc : c₁ = c₂)
    (ht : c₁ = true → MProgSimW W callees ro R pSrc1 pBin1)
    (hf : c₁ = false → MProgSimW W callees ro R pSrc2 pBin2) :
    MProgSimW W callees ro R (if c₁ then pSrc1 else pSrc2) (if c₂ then pBin1 else pBin2) := by
  subst hc
  exact MProgSimW.ite ht hf

/-- Prop-condition congruence rule for `MProgSimW`. -/
theorem MProgSimW.ite_prop_congr {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    {c₁ c₂ : Prop} [Decidable c₁] [Decidable c₂] {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (hc : c₁ ↔ c₂)
    (ht : c₁ → MProgSimW W callees ro R pSrc1 pBin1)
    (hf : ¬ c₁ → MProgSimW W callees ro R pSrc2 pBin2) :
    MProgSimW W callees ro R (if c₁ then pSrc1 else pSrc2) (if c₂ then pBin1 else pBin2) := by
  by_cases h1 : c₁
  · have h2 : c₂ := hc.mp h1
    simp only [h1, h2, ↓reduceIte]
    exact ht h1
  · have h2 : ¬ c₂ := fun h => h1 (hc.mpr h)
    simp only [h1, h2, ↓reduceIte]
    exact hf h1

/-! ### Memory, Call, & Atomic Congruence Lemmas for `MProgRefinesW` -/

theorem sim_readMem_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {addr₁ addr₂ : BitVec 64} {w : MemWidth}
    {kSrc kBin : List (BitVec 8) → MProg α}
    (haddr : addr₁ = addr₂)
    (hk : ∀ bs, MProgRefinesW W callees ro (kSrc bs) (kBin bs)) :
    MProgRefinesW W callees ro (.readMem addr₁ w kSrc) (.readMem addr₂ w kBin) := by
  subst haddr
  simpa only [MProg.load, MProg.readMem_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.load addr₁ w)) hk

theorem sim_readMem16_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {addr₁ addr₂ : BitVec 64} {kSrc kBin : List (BitVec 8) → MProg α}
    (haddr : addr₁ = addr₂)
    (hk : ∀ bs, MProgRefinesW W callees ro (kSrc bs) (kBin bs)) :
    MProgRefinesW W callees ro (.readMem16 addr₁ kSrc) (.readMem16 addr₂ kBin) := by
  subst haddr
  simpa only [MProg.load16, MProg.readMem16_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.load16 addr₁)) hk

theorem sim_readMem32_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {addr₁ addr₂ : BitVec 64} {kSrc kBin : List (BitVec 8) → MProg α}
    (haddr : addr₁ = addr₂)
    (hk : ∀ bs, MProgRefinesW W callees ro (kSrc bs) (kBin bs)) :
    MProgRefinesW W callees ro (.readMem32 addr₁ kSrc) (.readMem32 addr₂ kBin) := by
  subst haddr
  simpa only [MProg.load32, MProg.readMem32_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.load32 addr₁)) hk

theorem sim_writeMem_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {addr₁ addr₂ : BitVec 64} {patch₁ patch₂ : List (BitVec 8)}
    {kSrc kBin : MProg α}
    (haddr : addr₁ = addr₂) (hpatch : patch₁ = patch₂)
    (hk : MProgRefinesW W callees ro kSrc kBin) :
    MProgRefinesW W callees ro (.writeMem addr₁ patch₁ kSrc) (.writeMem addr₂ patch₂ kBin) := by
  subst haddr; subst hpatch
  simpa only [MProg.store, MProg.writeMem_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.store addr₁ patch₁)) (fun _ => hk)

theorem sim_readAtomic_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {addr₁ addr₂ : BitVec 64} {w : MemWidth}
    {kSrc kBin : List (BitVec 8) → MProg α}
    (haddr : addr₁ = addr₂)
    (hk : ∀ bs, MProgRefinesW W callees ro (kSrc bs) (kBin bs)) :
    MProgRefinesW W callees ro (.readAtomic addr₁ w kSrc) (.readAtomic addr₂ w kBin) := by
  subst haddr
  simpa only [MProg.loadAtomic, MProg.readAtomic_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.loadAtomic addr₁ w)) hk

theorem sim_writeAtomic_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {addr₁ addr₂ : BitVec 64} {w : MemWidth}
    {patch₁ patch₂ : List (BitVec 8)} {kSrc kBin : MProg α}
    (haddr : addr₁ = addr₂) (hpatch : patch₁ = patch₂)
    (hk : MProgRefinesW W callees ro kSrc kBin) :
    MProgRefinesW W callees ro (.writeAtomic addr₁ w patch₁ kSrc)
      (.writeAtomic addr₂ w patch₂ kBin) := by
  subst haddr; subst hpatch
  simpa only [MProg.storeAtomic, MProg.writeAtomic_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.storeAtomic addr₁ w patch₁))
      (fun _ => hk)

theorem sim_atomicRmwOp_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {op : AtomicRmwOp} {w : MemWidth} {addr₁ addr₂ val₁ val₂ : BitVec 64}
    {kSrc kBin : List (BitVec 8) → MProg α}
    (haddr : addr₁ = addr₂) (hval : val₁ = val₂)
    (hk : ∀ bs, MProgRefinesW W callees ro (kSrc bs) (kBin bs)) :
    MProgRefinesW W callees ro (.atomicRmwOp op w addr₁ val₁ kSrc)
      (.atomicRmwOp op w addr₂ val₂ kBin) := by
  subst haddr; subst hval
  simpa only [MProg.atomicRmw, MProg.atomicRmwOp_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.atomicRmw op w addr₁ val₁)) hk

theorem sim_casOp_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {w : MemWidth} {addr₁ addr₂ cmp₁ cmp₂ newVal₁ newVal₂ : BitVec 64}
    {kSrc kBin : List (BitVec 8) → MProg α}
    (haddr : addr₁ = addr₂) (hcmp : cmp₁ = cmp₂) (hnew : newVal₁ = newVal₂)
    (hk : ∀ bs, MProgRefinesW W callees ro (kSrc bs) (kBin bs)) :
    MProgRefinesW W callees ro (.casOp w addr₁ cmp₁ newVal₁ kSrc)
      (.casOp w addr₂ cmp₂ newVal₂ kBin) := by
  subst haddr; subst hcmp; subst hnew
  simpa only [MProg.cas, MProg.casOp_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.cas w addr₁ cmp₁ newVal₁)) hk

theorem sim_stxrOp_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {w : MemWidth} {addr₁ addr₂ : BitVec 64}
    {patch₁ patch₂ : List (BitVec 8)} {kSrc kBin : BitVec 32 → MProg α}
    (haddr : addr₁ = addr₂) (hpatch : patch₁ = patch₂)
    (hk : ∀ st, MProgRefinesW W callees ro (kSrc st) (kBin st)) :
    MProgRefinesW W callees ro (.stxrOp w addr₁ patch₁ kSrc)
      (.stxrOp w addr₂ patch₂ kBin) := by
  subst haddr; subst hpatch
  simpa only [MProg.stxr, MProg.stxrOp_bind, MProg.ret_bind] using
    MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.stxr w addr₁ patch₁)) hk

theorem sim_call_args_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {sym : SymId} {args₁ args₂ : List Val} {rc : Nat}
    {kSrc kBin : List Val → MProg α}
    (hargs : args₁ = args₂)
    (hk : ∀ rv, MProgRefinesW W callees ro (kSrc rv) (kBin rv)) :
    MProgRefinesW W callees ro (.call sym args₁ rc kSrc) (.call sym args₂ rc kBin) := by
  subst hargs
  exact sim_call_congrW hk

theorem sim_callIndirect_args_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {target₁ target₂ : BitVec 64} {args₁ args₂ : List Val} {rc : Nat}
    {kSrc kBin : List Val → MProg α}
    (htgt : target₁ = target₂) (hargs : args₁ = args₂)
    (hk : ∀ rv, MProgRefinesW W callees ro (kSrc rv) (kBin rv)) :
    MProgRefinesW W callees ro (.callIndirect target₁ args₁ rc kSrc)
      (.callIndirect target₂ args₂ rc kBin) := by
  subst htgt; subst hargs
  exact sim_callIndirect_congrW hk

theorem sim_callIndirectSret_args_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {target₁ target₂ : BitVec 64} {args₁ args₂ : List Val} {rc : Nat}
    {kSrc kBin : List Val → MProg α}
    (htgt : target₁ = target₂) (hargs : args₁ = args₂)
    (hk : ∀ rv, MProgRefinesW W callees ro (kSrc rv) (kBin rv)) :
    MProgRefinesW W callees ro (.callIndirectSret target₁ args₁ rc kSrc)
      (.callIndirectSret target₂ args₂ rc kBin) := by
  subst htgt; subst hargs
  exact sim_callIndirectSret_congrW hk

theorem sim_tailCall_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {sym : SymId} {args₁ args₂ : List Val} (hargs : args₁ = args₂) :
    MProgRefinesW W callees ro (.tailCall sym args₁ : MProg α) (.tailCall sym args₂) := by
  subst hargs
  exact MProgRefinesW.refl W callees ro _

theorem sim_tailCallIndirect_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {target₁ target₂ : BitVec 64} {args₁ args₂ : List Val}
    (htgt : target₁ = target₂) (hargs : args₁ = args₂) :
    MProgRefinesW W callees ro (.tailCallIndirect target₁ args₁ : MProg α)
      (.tailCallIndirect target₂ args₂) := by
  subst htgt; subst hargs
  exact MProgRefinesW.refl W callees ro _

theorem sim_callNoRet_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {sym : SymId} {args₁ args₂ : List Val} (hargs : args₁ = args₂) :
    MProgRefinesW W callees ro (.callNoRet sym args₁ : MProg α) (.callNoRet sym args₂) := by
  subst hargs
  exact MProgRefinesW.refl W callees ro _

/-! ### `MProgPureRefines` Combinators -/

theorem MProgPureRefines.refl {α : Type} (ro : List ReadRegion) (p : MProg α) :
    MProgPureRefines ro [] p p :=
  fun _ _ rwOut h => ⟨rwOut, h, rfl⟩

theorem MProgPureRefines.of_eq {α : Type} {ro : List ReadRegion}
    {pSrc pBin : MProg α} (h : pSrc = pBin) :
    MProgPureRefines ro [] pSrc pBin :=
  h ▸ MProgPureRefines.refl ro pSrc

theorem MProgPureRefines.of_eq_left {α : Type} {ro : List ReadRegion} {rwPrefix : List RWRegion}
    {pSrc₁ pSrc₂ pBin : MProg α} (h : pSrc₁ = pSrc₂)
    (href : MProgPureRefines ro rwPrefix pSrc₂ pBin) :
    MProgPureRefines ro rwPrefix pSrc₁ pBin :=
  h ▸ href

theorem MProgPureRefines.of_eq_right {α : Type} {ro : List ReadRegion} {rwPrefix : List RWRegion}
    {pSrc pBin₁ pBin₂ : MProg α} (h : pBin₁ = pBin₂)
    (href : MProgPureRefines ro rwPrefix pSrc pBin₁) :
    MProgPureRefines ro rwPrefix pSrc pBin₂ :=
  h ▸ href

theorem MProgPureRefines.of_eval_eq {α : Type} {ro : List ReadRegion}
    {pSrc pBin : MProg α}
    (heq : ∀ rwIn, evalMProgPure ro pSrc rwIn = evalMProgPure ro pBin rwIn) :
    MProgPureRefines ro [] pSrc pBin :=
  fun rwIn _ rwOut h => ⟨rwOut, by simp only [List.nil_append]; rw [← heq rwIn]; exact h, rfl⟩

theorem MProgPureRefines.of_bind_eq {α β : Type} {ro : List ReadRegion}
    {pSrc pBin : MProg α} {fSrc fBin : α → MProg β}
    (hp : MProgPureRefines ro [] pSrc pBin)
    (hf : ∀ a, MProgPureRefines ro [] (fSrc a) (fBin a)) :
    MProgPureRefines ro [] (pSrc.bind fSrc) (pBin.bind fBin) := by
  intro rwIn b rwOut h
  rw [evalMProgPure_bind] at h
  cases h1 : evalMProgPure ro pSrc rwIn with
  | none => simp [h1] at h
  | some st =>
      rcases st with ⟨a, rwMid⟩
      simp only [h1, Option.bind_some] at h
      rcases hp rwIn a rwMid h1 with ⟨rwMid', hpBin, hdrop1⟩
      simp only [List.length_nil, List.drop_zero] at hdrop1
      subst hdrop1
      rcases hf a rwMid' b rwOut h with ⟨rwOut', hfBin, hdrop2⟩
      simp only [List.length_nil, List.drop_zero] at hdrop2
      subst hdrop2
      refine ⟨rwOut', ?_, rfl⟩
      rw [evalMProgPure_bind]
      simp only [List.nil_append] at hpBin hfBin ⊢
      rw [hpBin]
      exact hfBin

theorem MProgPureRefines.trans {α : Type} {ro : List ReadRegion} {rwPrefix : List RWRegion}
    {p1 p2 p3 : MProg α}
    (h12 : MProgPureRefines ro [] p1 p2)
    (h23 : MProgPureRefines ro rwPrefix p2 p3) :
    MProgPureRefines ro rwPrefix p1 p3 := by
  intro rwIn a rwOut h1
  rcases h12 rwIn a rwOut h1 with ⟨rwMid, h2, hdrop⟩
  simp only [List.length_nil, List.drop_zero] at hdrop
  subst hdrop
  exact h23 rwIn a rwMid h2

/-! ## 2. Automated Equivalence Tactics (`vdec_tv_pure`, `vdec_tv_pure_with`, `vdec_tv_mprog`) -/

/-- Extensible architecture-specific step hook for `vdec_tv_mprog_step` (defaults to failing;
    `ProofLib.VDec.Transfer.AutoEquiv` extends it with ARM64 `MProgRefines` / `MProgSim` rules). -/
syntax "vdec_tv_mprog_arch_step" : tactic
macro_rules
  | `(tactic| vdec_tv_mprog_arch_step) => `(tactic| fail)

/-- Close a leaf pure equivalence goal using fast kernel tiers first and full `vdec_bv_solve`
    as fallback. -/
macro "vdec_tv_pure_leaf" : tactic =>
  `(tactic| (
    try simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq,
      VDec.IR.Val.i64.injEq, VDec.IR.Val.i32.injEq, VDec.IR.Val.v128.injEq,
      VDec.High.LoopStep.cont.injEq, VDec.High.LoopStep.done.injEq,
      and_true, true_and]
    all_goals (try repeat' constructor)
    all_goals (first
      | rfl
      | assumption
      | contradiction
      | omega
      | vdec_bv_solve_fast
      | (exfalso; vdec_bv_solve_fast)
      | (apply congrArg
         try simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq,
           VDec.IR.Val.i64.injEq, VDec.IR.Val.i32.injEq, VDec.IR.Val.v128.injEq,
           VDec.High.LoopStep.cont.injEq, VDec.High.LoopStep.done.injEq,
           and_true, true_and]
         all_goals (try repeat' constructor)
         all_goals (first | rfl | vdec_bv_solve_fast | vdec_bv_solve))
      | (exfalso; vdec_bv_solve)
      | vdec_bv_solve)))

/-- Fast early closer / contradictory-branch pruner run after each `if`/`match` split inside
    `vdec_tv_pure`. -/
macro "vdec_tv_pure_try_fast" : tactic =>
  `(tactic| (
    focus (
      try vdec_bv_pre_fuse
      try simp only [ite_true, ite_false, Bool.true_eq_false, Bool.false_eq_true,
        Option.some.injEq, List.cons.injEq, Prod.mk.injEq,
        VDec.IR.Val.i64.injEq, VDec.IR.Val.i32.injEq, VDec.IR.Val.v128.injEq,
        VDec.High.LoopStep.cont.injEq, VDec.High.LoopStep.done.injEq,
        and_true, true_and] at *
      first
        | rfl
        | assumption
        | contradiction
        | omega
        | (exfalso; vdec_bv_solve_fast)
        | (all_goals (try repeat' constructor)
           all_goals (first
             | rfl
             | assumption
             | contradiction
             | omega
             | vdec_bv_solve_fast
             | (apply congrArg
                try simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq,
                  VDec.IR.Val.i64.injEq, VDec.IR.Val.i32.injEq, VDec.IR.Val.v128.injEq,
                  VDec.High.LoopStep.cont.injEq, VDec.High.LoopStep.done.injEq,
                  and_true, true_and]
                all_goals (try repeat' constructor)
                all_goals (first | rfl | vdec_bv_solve_fast)))))))

/-- Single bounded split-and-prune step for `vdec_tv_pure`. -/
macro "vdec_tv_pure_step" : tactic =>
  `(tactic| (
    first
      | vdec_tv_pure_try_fast
      | (split <;> try vdec_tv_pure_try_fast)))

/-- Automated pure bitvector + branch equivalence prover (strictly kernel-checked). -/
macro "vdec_tv_pure" : tactic =>
  `(tactic| (
    try intros
    try vdec_bv_pre_fuse
    try simp only [Option.some.injEq, List.cons.injEq, Prod.mk.injEq,
      VDec.IR.Val.i64.injEq, VDec.IR.Val.i32.injEq, VDec.IR.Val.v128.injEq,
      VDec.High.LoopStep.cont.injEq, VDec.High.LoopStep.done.injEq,
      and_true, true_and]
    all_goals (try repeat' constructor)
    all_goals (
      try (vdec_tv_pure_step <;>
        try (vdec_tv_pure_step <;>
          try (vdec_tv_pure_step <;>
            try (vdec_tv_pure_step <;>
              try (vdec_tv_pure_step <;>
                try (vdec_tv_pure_step <;>
                  try (vdec_tv_pure_step <;>
                    try vdec_tv_pure_step)))))))
      all_goals vdec_tv_pure_leaf)))

/-- Unfold the given definitions (`dsimp only [...]`) and discharge the resulting pure equivalence
    goal via `vdec_tv_pure`. -/
macro "vdec_tv_pure_with" "[" ids:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    try intros
    try dsimp only [$ids,*]
    vdec_tv_pure))

/-- Normalize monad laws and flags on `MProgRefinesW` / `MProgSimW` (and ARM64 specialization)
    goals without unfolding smart constructors prematurely. -/
macro "vdec_tv_mprog_norm" : tactic =>
  `(tactic| (
    try intros
    try vdec_bv_pre_fuse
    try simp only [MProg.ret_bind, MProg.fail_bind, MProg.bind_ret, MProg.bind_assoc,
      MProg.map, ite_true, ite_false]))

/-- Single structural progress step for `vdec_tv_mprog` (architecture-neutral `MProgRefinesW` /
    `MProgSimW` rules plus `vdec_tv_mprog_arch_step` hook). -/
macro "vdec_tv_mprog_step" : tactic =>
  `(tactic| (
    vdec_tv_mprog_norm
    first
      | assumption
      | contradiction
      | vdec_tv_mprog_arch_step
      | exact MProgRefinesW.refl _ _ _ _
      | exact MProgRefinesW.fail_left _ _ _ _
      | exact MProgSimW.refl _ _ _ _
      | (apply MProgRefinesW.of_pure_ret; vdec_tv_pure)
      | (apply MProgSimW.ret_refl; assumption)
      | (refine MProgSimW.of_pure_ret ?_ ?_; focus assumption; focus vdec_tv_pure)
      | (refine sim_undef64_congrW (fun _ => ?_))
      | (refine sim_readMem_congrW ?_ (fun _ => ?_); focus vdec_tv_pure)
      | (refine sim_readMem16_congrW ?_ (fun _ => ?_); focus vdec_tv_pure)
      | (refine sim_readMem32_congrW ?_ (fun _ => ?_); focus vdec_tv_pure)
      | (refine sim_writeMem_congrW ?_ ?_ ?_; focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_readAtomic_congrW ?_ (fun _ => ?_); focus vdec_tv_pure)
      | (refine sim_writeAtomic_congrW ?_ ?_ ?_; focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_atomicRmwOp_congrW ?_ ?_ (fun _ => ?_); focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_casOp_congrW ?_ ?_ ?_ (fun _ => ?_);
           focus vdec_tv_pure; focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_stxrOp_congrW ?_ ?_ (fun _ => ?_); focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_call_congrW (fun _ => ?_))
      | (refine sim_call_args_congrW ?_ (fun _ => ?_); focus vdec_tv_pure)
      | (refine sim_callIndirect_congrW (fun _ => ?_))
      | (refine sim_callIndirect_args_congrW ?_ ?_ (fun _ => ?_);
           focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_callIndirectSret_congrW (fun _ => ?_))
      | (refine sim_callIndirectSret_args_congrW ?_ ?_ (fun _ => ?_);
           focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_tailCall_congrW ?_; focus vdec_tv_pure)
      | (refine sim_tailCallIndirect_congrW ?_ ?_; focus vdec_tv_pure; focus vdec_tv_pure)
      | (refine sim_callNoRet_congrW ?_; focus vdec_tv_pure)
      | (refine MProgRefinesW.ite ?_ ?_)
      | (refine MProgRefinesW.ite_prop ?_ ?_)
      | (refine MProgRefinesW.ite_congr ?_ ?_ ?_; focus vdec_tv_pure_try_fast)
      | (refine MProgRefinesW.ite_prop_congr ?_ ?_ ?_; focus vdec_tv_pure_try_fast)
      | (simp only [MProg.load, MProg.load16, MProg.load32, MProg.store,
           MProg.loadAtomic, MProg.storeAtomic, MProg.atomicRmw, MProg.cas, MProg.stxr,
           MProg.doCall, MProg.doCallIndirect, MProg.doCallIndirectSret, MProg.undef64M,
           MProg.undef64_bind, MProg.readMem_bind, MProg.readMem16_bind, MProg.readMem32_bind,
           MProg.writeMem_bind, MProg.readAtomic_bind, MProg.writeAtomic_bind,
           MProg.atomicRmwOp_bind, MProg.casOp_bind, MProg.stxrOp_bind,
           MProg.call_bind, MProg.callIndirect_bind, MProg.callIndirectSret_bind, MProg.tailCall_bind,
           MProg.tailCallIndirect_bind, MProg.callNoRet_bind, MProg.ret_bind])
      | (refine MProgRefinesW.bind ?_ (fun _ => ?_))
      | (refine MProgSimW.ite ?_ ?_)
      | (refine MProgSimW.ite_prop ?_ ?_)
      | (refine MProgSimW.ite_congr ?_ ?_ ?_; focus vdec_tv_pure_try_fast)
      | (refine MProgSimW.ite_prop_congr ?_ ?_ ?_; focus vdec_tv_pure_try_fast)
      | (refine MProgSimW.bind ?_ (fun _ => ?_))
      | (exfalso; vdec_tv_pure_try_fast)
      | split
      | (apply MProgRefinesW.of_eq; vdec_tv_pure)
      | (apply MProgSimW.of_eq; vdec_tv_pure)))

/-- Structural `MProgRefinesW` / `MProgSimW` automation tactic. -/
macro "vdec_tv_mprog" : tactic =>
  `(tactic| (
    repeat (any_goals vdec_tv_mprog_step)))

/-! ## 3. Structured Loop, Fuel-Monotonicity, Unrolling, LICM, & Inlining Auto-Combinators (`VDecWorld`) -/

/-! ### Lockstep `whileStepM` Simulation & Fuel Monotonicity -/

theorem sim_whileStepM_lockstepW (W : VDecWorld) {σ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion)
    (stepSrc stepBin : σ → MProg (VDec.High.LoopStep σ ρ))
    (hstep : ∀ s, MProgRefinesW W callees ro (stepSrc s) (stepBin s)) :
    ∀ (fuel : Nat) (s : σ),
      MProgRefinesW W callees ro (whileStepM stepSrc fuel s) (whileStepM stepBin fuel s)
  | 0, _ => MProgRefinesW.refl W callees ro .fail
  | fuel + 1, s => by
      simp only [whileStepM_succ]
      refine MProgRefinesW.bind (hstep s) ?_
      intro res
      cases res with
      | cont s' => exact sim_whileStepM_lockstepW W callees ro stepSrc stepBin hstep fuel s'
      | done r => exact MProgRefinesW.refl W callees ro (.ret r)

theorem MProgRefinesW.whileStepM_fuel_mono (W : VDecWorld) {σ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (step : σ → MProg (VDec.High.LoopStep σ ρ)) :
    ∀ {f1 f2 : Nat} (_hle : f1 ≤ f2) (s : σ),
      MProgRefinesW W callees ro (whileStepM step f1 s) (whileStepM step f2 s)
  | 0, f2, _, s => MProgRefinesW.fail_left W callees ro (whileStepM step f2 s)
  | _ + 1, 0, hle, _ => by omega
  | f1 + 1, f2 + 1, hle, s => by
      simp only [whileStepM_succ]
      refine MProgRefinesW.bind (MProgRefinesW.refl W callees ro (step s)) ?_
      intro res
      cases res with
      | cont s' =>
          exact MProgRefinesW.whileStepM_fuel_mono W callees ro step (Nat.le_of_succ_le_succ hle) s'
      | done r => exact MProgRefinesW.refl W callees ro (.ret r)

theorem sim_whileStepM_lockstep_fuelW (W : VDecWorld) {σ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion)
    (stepSrc stepBin : σ → MProg (VDec.High.LoopStep σ ρ))
    (hstep : ∀ s, MProgRefinesW W callees ro (stepSrc s) (stepBin s))
    {f1 f2 : Nat} (hle : f1 ≤ f2) (s : σ) :
    MProgRefinesW W callees ro (whileStepM stepSrc f1 s) (whileStepM stepBin f2 s) :=
  MProgRefinesW.trans
    (sim_whileStepM_lockstepW W callees ro stepSrc stepBin hstep f1 s)
    (MProgRefinesW.whileStepM_fuel_mono W callees ro stepBin hle s)

theorem sim_whileStepM_lockstep_stateW (W : VDecWorld) {σ₁ σ₂ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (SRel : σ₁ → σ₂ → Prop)
    (stepSrc : σ₁ → MProg (VDec.High.LoopStep σ₁ ρ))
    (stepBin : σ₂ → MProg (VDec.High.LoopStep σ₂ ρ))
    (hstep : ∀ s₁ s₂ (kSrc : σ₁ → MProg ρ) (kBin : σ₂ → MProg ρ),
      SRel s₁ s₂ →
      (∀ s₁' s₂', SRel s₁' s₂' → MProgRefinesW W callees ro (kSrc s₁') (kBin s₂')) →
      MProgRefinesW W callees ro
        ((stepSrc s₁).bind fun | .cont s₁' => kSrc s₁' | .done r => .ret r)
        ((stepBin s₂).bind fun | .cont s₂' => kBin s₂' | .done r => .ret r)) :
    ∀ {f1 f2 : Nat} (_hle : f1 ≤ f2) {s₁ : σ₁} {s₂ : σ₂},
      SRel s₁ s₂ →
      MProgRefinesW W callees ro (whileStepM stepSrc f1 s₁) (whileStepM stepBin f2 s₂)
  | 0, f2, _, _, s₂, _ => MProgRefinesW.fail_left W callees ro (whileStepM stepBin f2 s₂)
  | _ + 1, 0, hle, _, _, _ => by omega
  | f1 + 1, f2 + 1, hle, s₁, s₂, hrel => by
      simp only [whileStepM_succ]
      exact hstep s₁ s₂ (whileStepM stepSrc f1) (whileStepM stepBin f2) hrel
        (fun s₁' s₂' hrel' =>
          sim_whileStepM_lockstep_stateW W callees ro SRel stepSrc stepBin hstep
            (Nat.le_of_succ_le_succ hle) hrel')

theorem sim_whileStepM_lockstep_relW (W : VDecWorld) {σ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    (stepSrc stepBin : σ → MProg (VDec.High.LoopStep σ ρ))
    (hstep : ∀ s, MProgSimW W callees ro R (stepSrc s) (stepBin s)) :
    ∀ (fuel : Nat) (s : σ),
      MProgSimW W callees ro R (whileStepM stepSrc fuel s) (whileStepM stepBin fuel s)
  | 0, _ => MProgSimW.fail_left W callees ro hRF .fail
  | fuel + 1, s => by
      simp only [whileStepM_succ]
      refine MProgSimW.bind (hstep s) ?_
      intro res
      cases res with
      | cont s' => exact sim_whileStepM_lockstep_relW W callees ro hRF stepSrc stepBin hstep fuel s'
      | done r => exact MProgSimW.ret_refl hRF r

theorem sim_whileStepM_lockstep_rel_fuelW (W : VDecWorld) {σ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    (stepSrc stepBin : σ → MProg (VDec.High.LoopStep σ ρ))
    (hstep : ∀ s, MProgSimW W callees ro R (stepSrc s) (stepBin s)) :
    ∀ {f1 f2 : Nat} (_hle : f1 ≤ f2) (s : σ),
      MProgSimW W callees ro R (whileStepM stepSrc f1 s) (whileStepM stepBin f2 s)
  | 0, f2, _, s => MProgSimW.fail_left W callees ro hRF (whileStepM stepBin f2 s)
  | _ + 1, 0, hle, _ => by omega
  | f1 + 1, f2 + 1, hle, s => by
      simp only [whileStepM_succ]
      refine MProgSimW.bind (hstep s) ?_
      intro res
      cases res with
      | cont s' =>
          exact sim_whileStepM_lockstep_rel_fuelW W callees ro hRF stepSrc stepBin hstep
            (Nat.le_of_succ_le_succ hle) s'
      | done r => exact MProgSimW.ret_refl hRF r

theorem sim_whileStepM_lockstep_map_relW (W : VDecWorld) {σ₁ σ₂ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    (f : σ₁ → σ₂)
    (stepSrc : σ₁ → MProg (VDec.High.LoopStep σ₁ ρ))
    (stepBin : σ₂ → MProg (VDec.High.LoopStep σ₂ ρ))
    (hstep : ∀ s₁ (kSrc : σ₁ → MProg ρ) (kBin : σ₂ → MProg ρ),
      (∀ s₁', MProgSimW W callees ro R (kSrc s₁') (kBin (f s₁'))) →
      MProgSimW W callees ro R
        ((stepSrc s₁).bind fun | .cont s₁' => kSrc s₁' | .done r => .ret r)
        ((stepBin (f s₁)).bind fun | .cont s₂' => kBin s₂' | .done r => .ret r)) :
    ∀ {f1 f2 : Nat} (_hle : f1 ≤ f2) (s₁ : σ₁),
      MProgSimW W callees ro R (whileStepM stepSrc f1 s₁) (whileStepM stepBin f2 (f s₁))
  | 0, f2, _, s₁ => MProgSimW.fail_left W callees ro hRF (whileStepM stepBin f2 (f s₁))
  | _ + 1, 0, hle, _ => by omega
  | f1 + 1, f2 + 1, hle, s₁ => by
      simp only [whileStepM_succ]
      exact hstep s₁ (whileStepM stepSrc f1) (whileStepM stepBin f2)
        (fun s₁' =>
          sim_whileStepM_lockstep_map_relW W callees ro hRF f stepSrc stepBin hstep
            (Nat.le_of_succ_le_succ hle) s₁')

/-! ### Ergonomic Arbitrary-Trip-Count `k`-Way Loop Unrolling -/

theorem sim_forRangeM_unroll_k_autoW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (n k : Nat) (_hk : 0 < k)
    (stepSrc : Nat → σ → MProg σ)
    (stepChunk : Nat → σ → MProg σ)
    (stepRem : Nat → σ → MProg σ)
    (hchunk : ∀ q st, q < n / k →
      MProgRefinesW W callees ro (forRangeFromM (q * k) k stepSrc st) (stepChunk q st))
    (hrem : ∀ i st, (n / k) * k ≤ i → i < n →
      MProgRefinesW W callees ro (stepSrc i st) (stepRem i st))
    (s : σ) :
    MProgRefinesW W callees ro
      (forRangeM n stepSrc s)
      ((forRangeM (n / k) stepChunk s).bind
        (forRangeFromM ((n / k) * k) (n % k) stepRem)) := by
  refine sim_loop_unroll_kW W callees ro 0 n k stepSrc stepChunk
    (forRangeFromM ((n / k) * k) (n % k) stepRem) ?_ ?_ s
  · intro q st hq
    simpa only [Nat.zero_add] using hchunk q st hq
  · intro st
    simp only [Nat.zero_add]
    refine sim_forRangeFromM_lockstepW W callees ro ((n / k) * k) (n % k) stepSrc stepRem ?_ st
    intro i st' hlo hhi
    exact hrem i st' hlo (by have := Nat.div_add_mod' n k; omega)

theorem sim_forRangeM_unroll_k_auto_relW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    (n k : Nat) (_hk : 0 < k)
    (stepSrc : Nat → σ → MProg σ)
    (stepChunk : Nat → σ → MProg σ)
    (stepRem : Nat → σ → MProg σ)
    (hchunk : ∀ q st, q < n / k →
      MProgSimW W callees ro R (forRangeFromM (q * k) k stepSrc st) (stepChunk q st))
    (hrem : ∀ i st, (n / k) * k ≤ i → i < n →
      MProgSimW W callees ro R (stepSrc i st) (stepRem i st))
    (s : σ) :
    MProgSimW W callees ro R
      (forRangeM n stepSrc s)
      ((forRangeM (n / k) stepChunk s).bind
        (forRangeFromM ((n / k) * k) (n % k) stepRem)) := by
  refine sim_loop_unroll_k_relW W callees ro hRF 0 n k stepSrc stepChunk
    (forRangeFromM ((n / k) * k) (n % k) stepRem) ?_ ?_ s
  · intro q st hq
    simpa only [Nat.zero_add] using hchunk q st hq
  · intro st
    simp only [Nat.zero_add]
    refine sim_forRangeFromM_lockstep_relW W callees ro hRF ((n / k) * k) (n % k) stepSrc stepRem ?_ st
    intro i st' hlo hhi
    exact hrem i st' hlo (by have := Nat.div_add_mod' n k; omega)

/-! ### Unconditional Read-Only LICM Hoisting (`VDecWorld`) -/

private theorem memWidth_bytes_posW (w : MemWidth) : 0 < w.bytes := by
  cases w <;> decide

private theorem rwRegionsOwnW_ro_overlap_false (W : VDecWorld) {ro : List SepRegion}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    ∀ (rw : List RWRegion),
      readRWRegions rw addr w ≠ .miss →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) (W.pure False)
  | [], hne => False.elim (hne rfl)
  | (base, obs) :: rest, hne => by
      rcases readMemRegions_soundW (W := W) hro with ⟨dq, Rro, hlen, hfwd, _⟩
      have hwpos : 0 < w.bytes := memWidth_bytes_posW w
      by_cases hfit : (addr - base).toNat + w.bytes ≤ obs.length
      · have hobsPos : 0 < obs.length := by omega
        have hstep : W.Entails (W.sepConj (rwRegionsOwnW W ((base, obs) :: rest)) (regionsOwnW W ro))
            (W.sepConj (W.sepConj (rwBytesOwnW W base obs) (W.ptsTo addr dq bs))
              (W.sepConj (rwRegionsOwnW W rest) Rro)) := by
          dsimp only [rwRegionsOwnW]
          refine W.entails_trans (W.sepConj_mono W.entails_refl hfwd) ?_
          rw [W.sepConj_assoc, W.sepConj_left_comm (rwRegionsOwnW W rest) (W.ptsTo addr dq bs),
            ← W.sepConj_assoc]
          exact W.entails_refl
        have hva : W.Entails (W.sepConj (rwBytesOwnW W base obs) (W.ptsTo addr dq bs))
            (W.sepConj (W.pure (base.toNat + obs.length ≤ W.vaLimit))
              (W.sepConj (rwBytesOwnW W base obs) (W.ptsTo addr dq bs))) := by
          refine W.entails_trans
            (W.sepConj_mono (W.assert_pure_left (rwBytesOwnW_va_bound (W := W) hobsPos)) W.entails_refl) ?_
          rw [W.sepConj_assoc]
          exact W.entails_refl
        refine W.entails_trans hstep ?_
        refine W.entails_trans (W.sepConj_mono hva W.entails_refl) ?_
        rw [W.sepConj_assoc]
        refine W.pure_sepConj_elim_left (fun hvaBnd => ?_)
        refine W.entails_trans
          (W.sepConj_mono (rwBytesOwnW_disjoint_ptsTo W base obs addr dq bs) W.entails_refl) ?_
        refine W.pure_sepConj_elim_left (fun hdisj => ?_)
        have hfalse : False := by
          have hvaLe : W.vaLimit ≤ 2 ^ 64 := W.vaLimit_le
          have hsub : (addr - base).toNat =
              (2 ^ 64 - base.toNat + addr.toNat) % 2 ^ 64 := BitVec.toNat_sub addr base
          have haddrLt : addr.toNat < 2 ^ 64 := addr.isLt
          have hbaseLt : base.toNat < 2 ^ 64 := base.isLt
          have hle : base.toNat ≤ addr.toNat := by
            by_cases h : base.toNat ≤ addr.toNat
            · exact h
            · have hlt' : addr.toNat < base.toNat := Nat.lt_of_not_ge h
              have hmod : (2 ^ 64 - base.toNat + addr.toNat) % 2 ^ 64 =
                  2 ^ 64 - base.toNat + addr.toNat := Nat.mod_eq_of_lt (by omega)
              rw [hmod] at hsub
              omega
          have hoff : (addr - base).toNat = addr.toNat - base.toNat := by
            have h1 : 2 ^ 64 - base.toNat + addr.toNat =
                (addr.toNat - base.toNat) + 2 ^ 64 := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsub
            exact hsub
          omega
        exact False.elim hfalse
      · have hrest : readRWRegions rest addr w ≠ .miss := by
          intro hmiss
          apply hne
          simp only [readRWRegions, hfit, decide_false, Bool.false_eq_true, ↓reduceIte, hmiss]
        have ih := rwRegionsOwnW_ro_overlap_false W hro rest hrest
        dsimp only [rwRegionsOwnW]
        rw [W.sepConj_assoc, W.sepConj_comm (rwBytesOwnW W base obs)]
        exact W.entails_trans (W.sepConj_mono ih W.entails_refl) (W.pure_sepConj_elim_left False.elim)

/-- Unconditionally introduce a read from a read-only region `ro` over any `W : VDecWorld`. -/
theorem sim_readMem_ro_introW (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (k : List (BitVec 8) → MProg α)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    MProgRefinesW W callees ro (k bs) ((MProg.load addr w).bind k) := by
  intro tailPost rw P Q _ hsrc
  simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind]
  cases hrw : readRWRegions rw addr w with
  | miss =>
      have hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs := by
        simp only [readStateMem, hrw, hro]
      exact MProgOkW.readMem hread hsrc
  | hit _ =>
      have hfalse : W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) (W.pure False) :=
        rwRegionsOwnW_ro_overlap_false W hro rw (by rw [hrw]; intro h; cases h)
      have hupd : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (W.sepConj (rwRegionsOwnW W rw)
            (W.sepConj (regionsOwnW W ro) (W.sepConj (W.pure False) P)))) := by
        rw [← W.sepConj_assoc]
        exact W.entails_trans (W.sepConj_mono_left P hfalse)
          (W.entails_trans (W.pure_sepConj_elim_left False.elim) (W.bupd_intro _))
      exact MProgOkW.bupd hupd (MProgOkW.pure_left False.elim)
  | uninit =>
      have hfalse : W.Entails (W.sepConj (rwRegionsOwnW W rw) (regionsOwnW W ro)) (W.pure False) :=
        rwRegionsOwnW_ro_overlap_false W hro rw (by rw [hrw]; intro h; cases h)
      have hupd : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
          (W.bupd (W.sepConj (rwRegionsOwnW W rw)
            (W.sepConj (regionsOwnW W ro) (W.sepConj (W.pure False) P)))) := by
        rw [← W.sepConj_assoc]
        exact W.entails_trans (W.sepConj_mono_left P hfalse)
          (W.entails_trans (W.pure_sepConj_elim_left False.elim) (W.bupd_intro _))
      exact MProgOkW.bupd hupd (MProgOkW.pure_left False.elim)

theorem sim_licm_hoist_whileStepM_elimW (W : VDecWorld) {σ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (step : List (BitVec 8) → σ → MProg (VDec.High.LoopStep σ ρ))
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (fuel : Nat) (s : σ) :
    MProgRefinesW W callees ro
      (whileStepM (fun st => (MProg.load addr w).bind (fun v => step v st)) fuel s)
      (whileStepM (step bs) fuel s) :=
  sim_whileStepM_lockstepW W callees ro _ _
    (fun st => sim_readMem_ro_elimW W callees ro addr w bs (fun v => step v st) hro) fuel s

theorem sim_licm_hoist_whileStepM_roW (W : VDecWorld) {σ ρ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (stepSrc : σ → MProg (VDec.High.LoopStep σ ρ))
    (stepBin : List (BitVec 8) → σ → MProg (VDec.High.LoopStep σ ρ))
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hstep : ∀ s, MProgRefinesW W callees ro (stepSrc s) (stepBin bs s))
    (fuel : Nat) (s : σ) :
    MProgRefinesW W callees ro
      (whileStepM stepSrc fuel s)
      ((MProg.load addr w).bind fun bs' => whileStepM (stepBin bs') fuel s) :=
  MProgRefinesW.trans
    (sim_whileStepM_lockstepW W callees ro stepSrc (stepBin bs) hstep fuel s)
    (sim_readMem_ro_introW W callees ro addr w bs (fun bs' => whileStepM (stepBin bs') fuel s) hro)

theorem sim_licm_hoist_forRangeM_roW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (n : Nat)
    (stepSrc : Nat → σ → MProg σ)
    (stepBin : List (BitVec 8) → Nat → σ → MProg σ)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hstep : ∀ i s, i < n → MProgRefinesW W callees ro (stepSrc i s) (stepBin bs i s))
    (s : σ) :
    MProgRefinesW W callees ro
      (forRangeM n stepSrc s)
      ((MProg.load addr w).bind fun bs' => forRangeM n (stepBin bs') s) :=
  MProgRefinesW.trans
    (sim_forRangeM_lockstepW W callees ro n stepSrc (stepBin bs) hstep s)
    (sim_readMem_ro_introW W callees ro addr w bs (fun bs' => forRangeM n (stepBin bs') s) hro)

/-! ### Callee Inlining Auto-Combinators (`VDecWorld`) -/

theorem sim_inline_callee_autoW (W : VDecWorld) (callees : CalleeEnvW W) (ro : List SepRegion)
    (sym : SymId) (args : List Val) (rc : Nat)
    (bodyInlined : MProg (List Val))
    (hbody : ∀ (spec : IRCallSpecW W) (rw : List RWRegion) (P R : W.Prop_),
      callees.hasCall sym spec →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (spec.pre args) R)) →
      MProgOkW W callees ro (fun _ => W.pure False) bodyInlined rw P
        (fun rv _ => W.sepConj
          (W.pure (rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x))
          (W.sepConj (spec.post args rv) R)) (some (W.pure False))) :
    MProgRefinesW W callees ro (MProg.doCall sym args rc) bodyInlined := by
  simpa only [MProg.doCall, MProg.bind_ret] using
    sim_inline_calleeW W callees ro sym args rc bodyInlined .ret hbody

theorem sim_inline_callee_bindW (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (sym : SymId) (args : List Val) (rc : Nat)
    (bodyInlined : MProg (List Val)) (kSrc kBin : List Val → MProg α)
    (hbody : ∀ (spec : IRCallSpecW W) (rw : List RWRegion) (P R : W.Prop_),
      callees.hasCall sym spec →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (spec.pre args) R)) →
      MProgOkW W callees ro (fun _ => W.pure False) bodyInlined rw P
        (fun rv _ => W.sepConj
          (W.pure (rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x))
          (W.sepConj (spec.post args rv) R)) (some (W.pure False)))
    (hk : ∀ rv, MProgRefinesW W callees ro (kSrc rv) (kBin rv)) :
    MProgRefinesW W callees ro ((MProg.doCall sym args rc).bind kSrc) (bodyInlined.bind kBin) :=
  MProgRefinesW.bind (sim_inline_callee_autoW W callees ro sym args rc bodyInlined hbody) hk

end VDec.Transfer
