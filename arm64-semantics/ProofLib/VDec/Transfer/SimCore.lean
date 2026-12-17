/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Transfer.ImperativeCore
public import ProofLib.VDec.High.Control

/-!
# Architecture-Neutral Relational Simulation & Optimization Transfer (`VDec.Transfer.SimCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `VDec.Transfer.Sim` (zero `AtomSep`/`SepProp` imports):
  provides general mutable refinement (`MProgRefinesW`) and relational region simulation
  (`MProgSimW`) over `VDec.Extract.MProg` and any `W : VDecWorld`, compositional congruence laws
  (`bind`, `ite`, `call`), and proved-once compiler-optimization transfer rules (lockstep loop
  simulation `sim_loop_lockstepW`, arbitrary-trip-count `k`-way unrolling `forRangeM_unroll_k` /
  `sim_loop_unroll_kW` / `forRange_unroll_k` / `forRangePure_unroll_k`, loop-invariant load
  hoisting `sim_licm_hoistW`, and callee inlining/monomorphization `MProgOkW.inline_callee` /
  `sim_inline_calleeW`).
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open AsmCore VDec.IR VDec.Extract VDec.High

/-! ## Architecture-Neutral Structural Inversion & Repacking Rules (`VDecWorld`) -/

/-- Weakest residual separation-logic frame over `W : VDecWorld` under which continuation `k`
    satisfies `MProgOkW` from read-write regions `rw` to postcondition `Q`. -/
@[expose] def wpFrameW (W : VDecWorld) (callees : CalleeEnvW W) (ro : List SepRegion)
    (tailPost : List Val → W.Prop_) {β : Type}
    (k : MProg β) (rw : List RWRegion) (Q : β → List RWRegion → W.Prop_)
    (tailReclaim : Option W.Prop_ := none) : W.Prop_ :=
  W.sepExists fun (P' : W.Prop_) =>
    W.sepConj (W.pure (MProgOkW W callees ro tailPost k rw P' Q tailReclaim)) P'

/-- Unpacking `wpFrameW` immediately yields `MProgOkW` for the continuation. -/
theorem MProgOkW.of_wpFrame {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {k : MProg β} {rw : List RWRegion} {Q : β → List RWRegion → W.Prop_} :
    MProgOkW W callees ro tailPost k rw (wpFrameW W callees ro tailPost k rw Q tailReclaim)
      Q tailReclaim :=
  MProgOkW.exists_left fun _ => MProgOkW.pure_left fun hok => hok

private theorem wpFrameW_ret {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {a0 : α} {f : α → MProg β} {rw : List RWRegion} {P : W.Prop_}
    {Q : β → List RWRegion → W.Prop_}
    (hokf : MProgOkW W callees ro tailPost (f a0) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (.ret a0) rw P
      (fun a rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (wpFrameW W callees ro tailPost (f a) rw' Q tailReclaim))) tailReclaim := by
  apply MProgOkW.ret
  have h1 : W.Entails P (wpFrameW W callees ro tailPost (f a0) rw Q tailReclaim) :=
    W.sepExists_intro P (W.pure_sepConj_intro_left hokf W.entails_refl)
  exact W.entails_trans (W.sepConj_mono W.entails_refl (W.sepConj_mono W.entails_refl h1))
    (W.bupd_intro _)

private theorem mprogOkW_bind_inv_aux {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {β : Type}
    {m : MProg β} {rw : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost m rw P Q tailReclaim) :
    ∀ {α : Type} (p : MProg α) (f : α → MProg β),
      m = p.bind f →
      MProgOkW W callees ro tailPost p rw P
        (fun a rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (wpFrameW W callees ro tailPost (f a) rw' Q tailReclaim))) tailReclaim := by
  induction hok with
  | ret hpost =>
      intro α p f heq
      cases p with
      | ret a0 => rw [MProg.ret_bind] at heq; exact wpFrameW_ret (heq ▸ MProgOkCoreW.ret hpost)
      | _ => cases heq
  | undef64 hk ih =>
      intro α p f heq
      cases p with
      | ret a0 => rw [MProg.ret_bind] at heq; exact wpFrameW_ret (heq ▸ MProgOkCoreW.undef64 hk)
      | undef64 k' =>
          simp only [MProg.undef64_bind] at heq; cases heq
          exact MProgOkCoreW.undef64 (fun v => ih v (k' v) f rfl)
      | _ => cases heq
  | readMem hread hk ih =>
      intro α p f heq
      cases p with
      | ret a0 => rw [MProg.ret_bind] at heq; exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMem hread hk)
      | readMem addr' w' k' =>
          simp only [MProg.readMem_bind] at heq; cases heq
          exact MProgOkCoreW.readMem hread (ih (k' _) f rfl)
      | _ => cases heq
  | readMemPtsTo hlen hpre hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMemPtsTo hlen hpre hk)
      | readMem addr' w' k' =>
          simp only [MProg.readMem_bind] at heq; cases heq
          exact MProgOkCoreW.readMemPtsTo hlen hpre (ih (k' _) f rfl)
      | _ => cases heq
  | readMem16 hread hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq; exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMem16 hread hk)
      | readMem16 addr' k' =>
          simp only [MProg.readMem16_bind] at heq; cases heq
          exact MProgOkCoreW.readMem16 hread (ih (k' _) f rfl)
      | _ => cases heq
  | readMem16PtsTo hlen hpre hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMem16PtsTo hlen hpre hk)
      | readMem16 addr' k' =>
          simp only [MProg.readMem16_bind] at heq; cases heq
          exact MProgOkCoreW.readMem16PtsTo hlen hpre (ih (k' _) f rfl)
      | _ => cases heq
  | readMem32 hread hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq; exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMem32 hread hk)
      | readMem32 addr' k' =>
          simp only [MProg.readMem32_bind] at heq; cases heq
          exact MProgOkCoreW.readMem32 hread (ih (k' _) f rfl)
      | _ => cases heq
  | readMem32PtsTo hlen hpre hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMem32PtsTo hlen hpre hk)
      | readMem32 addr' k' =>
          simp only [MProg.readMem32_bind] at heq; cases heq
          exact MProgOkCoreW.readMem32PtsTo hlen hpre (ih (k' _) f rfl)
      | _ => cases heq
  | readMemN hread hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq; exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMemN hread hk)
      | readMemN addr' len' k' =>
          simp only [MProg.readMemN_bind] at heq; cases heq
          exact MProgOkCoreW.readMemN hread (ih (k' _) f rfl)
      | _ => cases heq
  | readMemNPtsTo hlen hpre hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.readMemNPtsTo hlen hpre hk)
      | readMemN addr' len' k' =>
          simp only [MProg.readMemN_bind] at heq; cases heq
          exact MProgOkCoreW.readMemNPtsTo hlen hpre (ih (k' _) f rfl)
      | _ => cases heq
  | writeMem hwrite hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq; exact wpFrameW_ret (heq ▸ MProgOkCoreW.writeMem hwrite hk)
      | writeMem addr' patch' k' =>
          simp only [MProg.writeMem_bind] at heq; cases heq
          exact MProgOkCoreW.writeMem hwrite (ih k' f rfl)
      | _ => cases heq
  | readAtomic hal hread hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.readAtomic hal hread hk)
      | readAtomic addr' w' k' =>
          simp only [MProg.readAtomic_bind] at heq; cases heq
          exact MProgOkCoreW.readAtomic hal hread (ih (k' _) f rfl)
      | _ => cases heq
  | writeAtomic hal hlen hwrite hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.writeAtomic hal hlen hwrite hk)
      | writeAtomic addr' w' patch' k' =>
          simp only [MProg.writeAtomic_bind] at heq; cases heq
          exact MProgOkCoreW.writeAtomic hal hlen hwrite (ih k' f rfl)
      | _ => cases heq
  | atomicRmwOp hal hread hwrite hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.atomicRmwOp hal hread hwrite hk)
      | atomicRmwOp op' w' addr' val' k' =>
          simp only [MProg.atomicRmwOp_bind] at heq; cases heq
          exact MProgOkCoreW.atomicRmwOp hal hread hwrite (ih (k' _) f rfl)
      | _ => cases heq
  | casOp hal hread hwrite hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.casOp hal hread hwrite hk)
      | casOp w' addr' cmp' newVal' k' =>
          simp only [MProg.casOp_bind] at heq; cases heq
          exact MProgOkCoreW.casOp hal hread hwrite (ih (k' _) f rfl)
      | _ => cases heq
  | stxrOp hal hlen hread hwrite hfuel hkS hkF ihS ihF =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.stxrOp hal hlen hread hwrite hfuel hkS hkF)
      | stxrOp w' addr' patch' k' =>
          simp only [MProg.stxrOp_bind] at heq; cases heq
          exact MProgOkCoreW.stxrOp hal hlen hread hwrite hfuel (ihS (k' 0#32) f rfl)
            (fun hpos => ihF hpos (k' 1#32) f rfl)
      | _ => cases heq
  | call hcall hpre hpost hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.call hcall hpre hpost hk)
      | call sym' args' rc' k' =>
          simp only [MProg.call_bind] at heq; cases heq
          exact MProgOkCoreW.call hcall hpre hpost
            (fun rv hlen hi64 => ih rv hlen hi64 (k' rv) f rfl)
      | _ => cases heq
  | callIndirect hcall hsret hpre hpost hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.callIndirect hcall hsret hpre hpost hk)
      | callIndirect target' args' rc' k' =>
          simp only [MProg.callIndirect_bind] at heq; cases heq
          exact MProgOkCoreW.callIndirect hcall hsret hpre hpost
            (fun rv hlen hi64 => ih rv hlen hi64 (k' rv) f rfl)
      | _ => cases heq
  | callIndirectSret hcall hsret hpre hpost hk ih =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.callIndirectSret hcall hsret hpre hpost hk)
      | callIndirectSret target' args' rc' k' =>
          simp only [MProg.callIndirectSret_bind] at heq; cases heq
          exact MProgOkCoreW.callIndirectSret hcall hsret hpre hpost
            (fun rv hlen hi64 => ih rv hlen hi64 (k' rv) f rfl)
      | _ => cases heq
  | tailCall hcall hpre hret =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.tailCall hcall hpre hret)
      | tailCall sym' args' =>
          simp only [MProg.tailCall_bind] at heq; cases heq
          exact MProgOkCoreW.tailCall hcall hpre hret
      | _ => cases heq
  | tailCallIndirect hcall hsret hpre hret =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.tailCallIndirect hcall hsret hpre hret)
      | tailCallIndirect target' args' =>
          simp only [MProg.tailCallIndirect_bind] at heq; cases heq
          exact MProgOkCoreW.tailCallIndirect hcall hsret hpre hret
      | _ => cases heq
  | callNoRet hcall hpre hfalse =>
      intro α p f heq
      cases p with
      | ret a0 =>
          rw [MProg.ret_bind] at heq
          exact wpFrameW_ret (heq ▸ MProgOkCoreW.callNoRet hcall hpre hfalse)
      | callNoRet sym' args' =>
          simp only [MProg.callNoRet_bind] at heq; cases heq
          exact MProgOkCoreW.callNoRet hcall hpre hfalse
      | _ => cases heq
  | bupd hupd _ ih => intro α p f heq; exact MProgOkCoreW.bupd hupd (ih p f heq)
  | pure_left _ ih => intro α p f heq; exact MProgOkCoreW.pure_left (fun hφ => ih hφ p f heq)
  | exists_left _ ih => intro α p f heq; exact MProgOkCoreW.exists_left (fun x => ih x p f heq)
  | materialize_uninit addr len _ ih =>
      intro α p f heq
      exact MProgOkCoreW.materialize_uninit addr len (fun bs hbs => ih bs hbs p f heq)

/-- Exact inversion of `MProgOkW` on `p.bind f` via `wpFrameW`. -/
theorem MProgOkW.bind_inv {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {p : MProg α} {f : α → MProg β}
    {rw : List RWRegion} {P : W.Prop_} {Q : β → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost (p.bind f) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost p rw P
      (fun a rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (wpFrameW W callees ro tailPost (f a) rw' Q tailReclaim))) tailReclaim :=
  mprogOkW_bind_inv_aux hok p f rfl

/-- General repacking bind rule for `MProgOkW`: allows `p` to return an arbitrary postcondition
    `Q1` which is repacked via `W.bupd` into `rwRegionsOwnW W (rwOf a) ∗ regionsOwnW W ro ∗ pOf a`
    before continuing with `f a`. -/
theorem MProgOkW.bind_repack {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α β : Type}
    {p : MProg α} {f : α → MProg β}
    {rw : List RWRegion} {P : W.Prop_}
    {Q1 : α → List RWRegion → W.Prop_} {Q2 : β → List RWRegion → W.Prop_}
    {rwOf : α → List RWRegion} {pOf : α → W.Prop_}
    (hp : MProgOkW W callees ro tailPost p rw P Q1 tailReclaim)
    (hrepack : ∀ a rw', W.Entails (Q1 a rw')
      (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf a)) (W.sepConj (regionsOwnW W ro) (pOf a)))))
    (hk : ∀ a, MProgOkW W callees ro tailPost (f a) (rwOf a) (pOf a) Q2 tailReclaim) :
    MProgOkW W callees ro tailPost (p.bind f) rw P Q2 tailReclaim := by
  induction hp with
  | ret hpost =>
      exact MProgOkCoreW.bupd (W.entails_trans hpost (W.bupd_bind (hrepack _ _))) (hk _)
  | undef64 _ ih => exact MProgOkCoreW.undef64 (fun v => ih v hrepack)
  | readMem hread _ ih => exact MProgOkCoreW.readMem hread (ih hrepack)
  | readMemPtsTo hlen hpre _ ih => exact MProgOkCoreW.readMemPtsTo hlen hpre (ih hrepack)
  | readMem16 hread _ ih => exact MProgOkCoreW.readMem16 hread (ih hrepack)
  | readMem16PtsTo hlen hpre _ ih => exact MProgOkCoreW.readMem16PtsTo hlen hpre (ih hrepack)
  | readMem32 hread _ ih => exact MProgOkCoreW.readMem32 hread (ih hrepack)
  | readMem32PtsTo hlen hpre _ ih => exact MProgOkCoreW.readMem32PtsTo hlen hpre (ih hrepack)
  | readMemN hread _ ih => exact MProgOkCoreW.readMemN hread (ih hrepack)
  | readMemNPtsTo hlen hpre _ ih => exact MProgOkCoreW.readMemNPtsTo hlen hpre (ih hrepack)
  | writeMem hwrite _ ih => exact MProgOkCoreW.writeMem hwrite (ih hrepack)
  | readAtomic hal hread _ ih => exact MProgOkCoreW.readAtomic hal hread (ih hrepack)
  | writeAtomic hal hlen hwrite _ ih => exact MProgOkCoreW.writeAtomic hal hlen hwrite (ih hrepack)
  | atomicRmwOp hal hread hwrite _ ih => exact MProgOkCoreW.atomicRmwOp hal hread hwrite (ih hrepack)
  | casOp hal hread hwrite _ ih => exact MProgOkCoreW.casOp hal hread hwrite (ih hrepack)
  | stxrOp hal hlen hread hwrite hfuel _ _ ihS ihF =>
      exact MProgOkCoreW.stxrOp hal hlen hread hwrite hfuel (ihS hrepack)
        (fun hpos => ihF hpos hrepack)
  | call hcall hpre hpost _ ih =>
      exact MProgOkCoreW.call hcall hpre hpost (fun rv hlen hi64 => ih rv hlen hi64 hrepack)
  | callIndirect hcall hsret hpre hpost _ ih =>
      exact MProgOkCoreW.callIndirect hcall hsret hpre hpost
        (fun rv hlen hi64 => ih rv hlen hi64 hrepack)
  | callIndirectSret hcall hsret hpre hpost _ ih =>
      exact MProgOkCoreW.callIndirectSret hcall hsret hpre hpost
        (fun rv hlen hi64 => ih rv hlen hi64 hrepack)
  | tailCall hcall hpre hret => exact MProgOkCoreW.tailCall hcall hpre hret
  | tailCallIndirect hcall hsret hpre hret => exact MProgOkCoreW.tailCallIndirect hcall hsret hpre hret
  | callNoRet hcall hpre hfalse => exact MProgOkCoreW.callNoRet hcall hpre hfalse
  | bupd hupd _ ih => exact MProgOkCoreW.bupd hupd (ih hrepack)
  | pure_left _ ih => exact MProgOkCoreW.pure_left (fun hφ => ih hφ hrepack)
  | exists_left _ ih => exact MProgOkCoreW.exists_left (fun x => ih x hrepack)
  | materialize_uninit addr len _ ih =>
      exact MProgOkCoreW.materialize_uninit addr len (fun bs hbs => ih bs hbs hrepack)

private theorem memWidth_bytes_pos (w : MemWidth) : 0 < w.bytes := by
  cases w <;> decide

private theorem readRWRegions_uninit_focusW {W : VDecWorld} {rw : List RWRegion}
    {addr : BitVec 64} {w : MemWidth}
    (hrw : readRWRegions rw addr w = .uninit) :
    ∃ (base : BitVec 64) (obs : List (Option (BitVec 8))) (R : W.Prop_),
      (addr - base).toNat + w.bytes ≤ obs.length ∧
      W.Entails (rwRegionsOwnW W rw) (W.sepConj (rwBytesOwnW W base obs) R) := by
  induction rw with
  | nil => simp [readRWRegions] at hrw
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      simp only [readRWRegions] at hrw
      split at hrw
      · next hle =>
          exact ⟨base, obs, rwRegionsOwnW W rest, of_decide_eq_true hle, W.entails_refl⟩
      · obtain ⟨b', o', R', hbnd, hent⟩ := ih hrw
        exact ⟨b', o', R', hbnd, W.entails_trans (W.sepConj_elim_right _ _) hent⟩

private theorem ro_hit_impossibleW {W : VDecWorld} {ro : List SepRegion}
    {rw : List RWRegion} {P : W.Prop_} {addr : BitVec 64} {w : MemWidth}
    {bsHit bs : List (BitVec 8)}
    (hrw : readRWRegions rw addr w = .hit bsHit)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) (W.pure False) := by
  obtain ⟨R1, hlen1, hfocus1, _⟩ := readRWRegions_soundW (W := W) hrw
  obtain ⟨dq, R2, hlen2, hfocus2, _⟩ := readMemRegions_soundW (W := W) hro
  have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.sepConj (W.ptsTo addr .full bsHit) (W.ptsTo addr dq bs)) :=
    W.entails_trans
      (W.sepConj_mono hfocus1 (W.entails_trans (W.sepConj_elim_left _ P) hfocus2))
      (W.sepConj_mono (W.sepConj_elim_left _ R1) (W.sepConj_elim_left _ R2))
  have h2 : W.Entails (W.sepConj (W.ptsTo addr .full bsHit) (W.ptsTo addr dq bs))
      (W.bupd (W.sepConj (W.ptsToUninit addr bsHit.length) (W.ptsTo addr dq bs))) :=
    W.entails_trans (W.sepConj_mono_left _ (W.ptsTo_uninit_of_full addr bsHit))
      (W.bupd_frame_r _ _)
  have h3 : W.Entails (W.sepConj (W.ptsToUninit addr bsHit.length) (W.ptsTo addr dq bs))
      (W.pure False) := by
    refine W.entails_trans W.ptsToUninit_disjoint_ptsTo (W.pure_elim fun hdisj => ?_)
    have hpos := memWidth_bytes_pos w
    exact W.pure_intro (by omega)
  exact W.entails_trans h1
    (W.entails_trans h2 (W.entails_trans (W.bupd_mono h3) W.bupd_pure_elim))

private theorem ro_uninit_impossibleW {W : VDecWorld} {ro : List SepRegion}
    {rw : List RWRegion} {P : W.Prop_} {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    (hrw : readRWRegions rw addr w = .uninit)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P)) (W.pure False) := by
  obtain ⟨base, obs, R1, hbnd, hfocus1⟩ := readRWRegions_uninit_focusW (W := W) hrw
  obtain ⟨dq, R2, hlen, hfocus2, _⟩ := readMemRegions_soundW (W := W) hro
  have h1 : W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
      (W.sepConj (rwBytesOwnW W base obs) (W.ptsTo addr dq bs)) :=
    W.entails_trans
      (W.sepConj_mono hfocus1 (W.entails_trans (W.sepConj_elim_left _ P) hfocus2))
      (W.sepConj_mono (W.sepConj_elim_left _ R1) (W.sepConj_elim_left _ R2))
  refine W.entails_trans h1
    (W.entails_trans (rwBytesOwnW_ptsTo_noOverlap W base obs addr dq bs) ?_)
  apply W.pure_elim
  intro hno
  have hbad := hno 0 w.bytes (memWidth_bytes_pos w) (by omega)
  simp only [BitVec.add_zero] at hbad
  exact W.pure_intro (hbad hbnd)

private theorem mprogOkW_readMem_ro_step_aux {W : VDecWorld}
    {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {m : MProg α} {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost m rw P Q tailReclaim) :
    ∀ (addr : BitVec 64) (w : MemWidth) (k : List (BitVec 8) → MProg α) (bs : List (BitVec 8))
      (pOut : MProg α),
      m = .readMem addr w k →
      readMemRegions (sepRegionsToMem ro) addr w = some bs →
      (∀ rw0 P0, readStateMem (sepRegionsToMem ro) rw0 addr w = some bs →
        MProgOkW W callees ro tailPost (k bs) rw0 P0 Q tailReclaim →
        MProgOkW W callees ro tailPost pOut rw0 P0 Q tailReclaim) →
      MProgOkW W callees ro tailPost pOut rw P Q tailReclaim := by
  induction hok with
  | @readMem addr' w' k' rw0 P0 Q0 bs' hread hk _ =>
      intro addr w k bs pOut heq hro hwrap
      cases heq
      have hread' := hread
      unfold readStateMem at hread'
      cases hrw : readRWRegions rw0 addr' w' with
      | miss =>
          rw [hrw, hro] at hread'
          cases hread'
          exact hwrap rw0 P0 hread hk
      | uninit =>
          rw [hrw] at hread'
          cases hread'
      | hit bsHit =>
          exact MProgOkW.assert_pure (ro_hit_impossibleW hrw hro) False.elim
  | @readMemPtsTo addr' w' k' rw0 P0 R0 Q0 dq' bs' hlen' hpre' hk _ =>
      intro addr w k bs pOut heq hro hwrap
      cases heq
      obtain ⟨dqRo, Rro, hlenRo, hfocusRo, _⟩ := readMemRegions_soundW (W := W) hro
      have hagree : W.Entails
          (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) P0))
          (W.pure (bs' = bs)) := by
        have h1 : W.Entails
            (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) P0))
            (W.sepConj (W.ptsTo addr' dq' bs') (W.ptsTo addr' dqRo bs)) :=
          W.entails_trans (W.sepConj_elim_right _ _)
            (W.entails_trans (W.sepConj_mono hfocusRo hpre')
              (W.entails_trans
                (W.sepConj_mono (W.sepConj_elim_left _ Rro) (W.sepConj_elim_left _ R0))
                (W.entails_of_eq (W.sepConj_comm _ _))))
        exact W.entails_trans h1 (W.ptsTo_agree (by omega))
      refine MProgOkW.assert_pure hagree fun hEq => ?_
      subst hEq
      cases hrw : readRWRegions rw0 addr' w' with
      | miss =>
          have hst : readStateMem (sepRegionsToMem ro) rw0 addr' w' = some bs' := by
            simp [readStateMem, hrw, hro]
          exact MProgOkW.conseq_pre hpre' (hwrap rw0 (W.sepConj (W.ptsTo addr' dq' bs') R0) hst hk)
      | hit bsHit =>
          exact MProgOkW.assert_pure (ro_hit_impossibleW hrw hro) False.elim
      | uninit =>
          exact MProgOkW.assert_pure (ro_uninit_impossibleW hrw hro) False.elim
  | bupd hupd _ ih =>
      intro addr w k bs pOut heq hro hwrap
      exact MProgOkCoreW.bupd hupd (ih addr w k bs pOut heq hro hwrap)
  | pure_left _ ih =>
      intro addr w k bs pOut heq hro hwrap
      exact MProgOkCoreW.pure_left (fun hφ => ih hφ addr w k bs pOut heq hro hwrap)
  | exists_left _ ih =>
      intro addr w k bs pOut heq hro hwrap
      exact MProgOkCoreW.exists_left (fun x => ih x addr w k bs pOut heq hro hwrap)
  | materialize_uninit addr' len' _ ih =>
      intro addr w k bs pOut heq hro hwrap
      exact MProgOkCoreW.materialize_uninit addr' len'
        (fun bs' hbs' => ih bs' hbs' addr w k bs pOut heq hro hwrap)
  | ret _ => intro _ _ _ _ _ heq _ _; cases heq
  | undef64 _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | readMem16 _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | readMem16PtsTo _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | readMem32 _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | readMem32PtsTo _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | readMemN _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | readMemNPtsTo _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | writeMem _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | readAtomic _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | writeAtomic _ _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | atomicRmwOp _ _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | casOp _ _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | stxrOp _ _ _ _ _ _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | call _ _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | callIndirect _ _ _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | callIndirectSret _ _ _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | tailCall _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | tailCallIndirect _ _ _ _ => intro _ _ _ _ _ heq _ _; cases heq
  | callNoRet _ _ _ => intro _ _ _ _ _ heq _ _; cases heq

/-- Any `MProgOkW` derivation on a read from a read-only region `ro` (`readMemRegions ... = some bs`)
    eliminates the read directly to `k bs`. -/
theorem MProgOkW.readMem_ro_elim {W : VDecWorld}
    {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_} {α : Type}
    {addr : BitVec 64} {w : MemWidth} {k : List (BitVec 8) → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {bs : List (BitVec 8)}
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hok : MProgOkW W callees ro tailPost (.readMem addr w k) rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost (k bs) rw P Q tailReclaim :=
  mprogOkW_readMem_ro_step_aux hok addr w k bs (k bs) rfl hro (fun _ _ _ h => h)

/-! ## Architecture-Neutral Mutable Refinement (`MProgRefinesW`) & Simulation (`MProgSimW`) -/

/-- Specification-preserving refinement between two `MProg` computations over any `W : VDecWorld`. -/
@[expose] def MProgRefinesW (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (pSrc pBin : MProg α) : Prop :=
  ∀ (tailPost : List Val → W.Prop_) (rw : List RWRegion) (P : W.Prop_)
    (Q : α → List RWRegion → W.Prop_) {tailReclaim : Option W.Prop_},
    MProgOkW W callees ro tailPost pSrc rw P Q tailReclaim →
    MProgOkW W callees ro tailPost pBin rw P Q tailReclaim

/-- Relational simulation between two `MProg` computations over any `W : VDecWorld` whose
    read-write region lists are linked by an arbitrary binary relation `R`. -/
@[expose] def MProgSimW (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (R : List RWRegion → List RWRegion → Prop)
    (pSrc pBin : MProg α) : Prop :=
  ∀ (tailPost : List Val → W.Prop_) (rwSrc rwBin : List RWRegion) (P : W.Prop_)
    (Q : α → List RWRegion → W.Prop_) {tailReclaim : Option W.Prop_},
    R rwSrc rwBin →
    MProgOkW W callees ro tailPost pSrc rwSrc P
      (fun a rwSrc' => W.sepConj (rwRegionsOwnW W rwSrc')
        (W.sepConj (regionsOwnW W ro) (Q a rwSrc'))) tailReclaim →
    MProgOkW W callees ro tailPost pBin rwBin P
      (fun a rwBin' => W.sepConj (rwRegionsOwnW W rwBin') (W.sepConj (regionsOwnW W ro)
        (W.sepExists fun rwSrc' => W.sepConj (W.pure (R rwSrc' rwBin')) (Q a rwSrc'))))
      tailReclaim

/-- A region relation `R rwSrc rwBin` is frame-preserving over `W : VDecWorld` when
    `rwRegionsOwnW W rwBin` decomposes into `W.sepConj (rwRegionsOwnW W rwSrc) F` with a
    `recombine` map preserving `R`. -/
structure RegionRelFrameW (W : VDecWorld) (R : List RWRegion → List RWRegion → Prop) : Prop where
  decompose : ∀ rwSrc rwBin, R rwSrc rwBin →
    ∃ (F : W.Prop_) (recombine : List RWRegion → List RWRegion),
      W.Entails (rwRegionsOwnW W rwBin) (W.sepConj (rwRegionsOwnW W rwSrc) F) ∧
      (∀ rwSrc', R rwSrc' (recombine rwSrc') ∧
        W.Entails (W.sepConj (rwRegionsOwnW W rwSrc') F) (rwRegionsOwnW W (recombine rwSrc')))

/-- Equality on `List RWRegion` is trivially frame-preserving over any `W : VDecWorld`. -/
theorem RegionRelFrameW.eq (W : VDecWorld) :
    RegionRelFrameW W (Eq : List RWRegion → List RWRegion → Prop) := by
  refine ⟨fun rwSrc rwBin hEq => ?_⟩
  subst hEq
  refine ⟨W.emp, id, ?_, ?_⟩
  · rw [W.sepConj_emp]; exact W.entails_refl
  · intro rwSrc'
    refine ⟨rfl, ?_⟩
    rw [W.sepConj_emp]; exact W.entails_refl

/-- Appending any extra scratch prefix satisfying `InvExtra` is frame-preserving over any
    `W : VDecWorld`. -/
theorem RegionRelFrameW.prefixRel (W : VDecWorld) (InvExtra : List RWRegion → Prop) :
    RegionRelFrameW W
      (fun rwSrc rwBin => ∃ rwExtra, rwBin = rwExtra ++ rwSrc ∧ InvExtra rwExtra) := by
  refine ⟨fun rwSrc rwBin ⟨rwExtra, hEq, hInv⟩ => ?_⟩
  subst hEq
  refine ⟨rwRegionsOwnW W rwExtra, (rwExtra ++ ·), ?_, ?_⟩
  · rw [rwRegionsOwnW_append, W.sepConj_comm]; exact W.entails_refl
  · intro rwSrc'
    refine ⟨⟨rwExtra, rfl, hInv⟩, ?_⟩
    rw [rwRegionsOwnW_append, W.sepConj_comm]; exact W.entails_refl

private theorem allocaRegionsMatchFrom_le_len {ab : AllocaId → BitVec 64} :
    ∀ (al : List Nat) (idx : Nat) (rw : List RWRegion),
      AllocaRegionsMatchFrom ab al idx rw → al.length ≤ rw.length
  | [], _, _, _ => Nat.zero_le _
  | _ :: rest, idx, [], hm => False.elim hm
  | _ :: rest, idx, _ :: rws, ⟨_, _, hrest⟩ => by
      have := allocaRegionsMatchFrom_le_len rest (idx + 1) rws hrest
      simp only [List.length_cons]; omega

private theorem allocaRegionsMatchFrom_replace_tail {ab : AllocaId → BitVec 64} :
    ∀ (al : List Nat) (idx : Nat) (p t1 t2 : List RWRegion),
      p.length = al.length →
      AllocaRegionsMatchFrom ab al idx (p ++ t1) →
      AllocaRegionsMatchFrom ab al idx (p ++ t2)
  | [], _, _, _, _, _, _ => trivial
  | _ :: _, _, [], _, _, hlen, _ => by simp at hlen
  | _ :: rest, idx, _ :: ps, t1, t2, hlen, ⟨hb, hl, hrest⟩ =>
      ⟨hb, hl, allocaRegionsMatchFrom_replace_tail rest (idx + 1) ps t1 t2
        (by simp at hlen; omega) hrest⟩

/-- Leading escaped stack `alloca` regions form a frame-preserving region relation over any
    `W : VDecWorld`. -/
theorem RegionRelFrameW.allocaPrefix (W : VDecWorld) (ab : AllocaId → BitVec 64)
    (allocas : List Nat) :
    RegionRelFrameW W (fun rwSrc rwBin =>
      AllocaRegionsMatch ab allocas rwBin ∧ rwBin.drop allocas.length = rwSrc) := by
  refine ⟨fun rwSrc rwBin ⟨hMatch, hDrop⟩ => ?_⟩
  have hle : allocas.length ≤ rwBin.length := allocaRegionsMatchFrom_le_len allocas 0 rwBin hMatch
  have hlenTake : (rwBin.take allocas.length).length = allocas.length := by
    simp [List.length_take, hle]
  have hsplit : rwBin = rwBin.take allocas.length ++ rwSrc := by
    rw [← hDrop, List.take_append_drop]
  refine ⟨rwRegionsOwnW W (rwBin.take allocas.length), (rwBin.take allocas.length ++ ·), ?_, ?_⟩
  · have h1 : rwRegionsOwnW W rwBin =
        W.sepConj (rwRegionsOwnW W (rwBin.take allocas.length)) (rwRegionsOwnW W rwSrc) := by
      rw [← rwRegionsOwnW_append, ← hsplit]
    rw [h1, W.sepConj_comm]; exact W.entails_refl
  · intro rwSrc'
    refine ⟨⟨allocaRegionsMatchFrom_replace_tail allocas 0 (rwBin.take allocas.length)
        rwSrc rwSrc' hlenTake (by rwa [← hsplit]), by simp [hlenTake]⟩, ?_⟩
    rw [rwRegionsOwnW_append, W.sepConj_comm]; exact W.entails_refl

/-! ### Reflexivity, Transitivity, & Congruence Laws (`VDecWorld`) -/

theorem MProgRefinesW.refl (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (p : MProg α) :
    MProgRefinesW W callees ro p p :=
  fun _ _ _ _ _ h => h

theorem MProgRefinesW.of_eq {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc pBin : MProg α} (h : pSrc = pBin) :
    MProgRefinesW W callees ro pSrc pBin := by
  subst h; exact MProgRefinesW.refl W callees ro pSrc

theorem MProgRefinesW.trans {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {p1 p2 p3 : MProg α}
    (h12 : MProgRefinesW W callees ro p1 p2)
    (h23 : MProgRefinesW W callees ro p2 p3) :
    MProgRefinesW W callees ro p1 p3 :=
  fun tailPost rw P Q _ h => h23 tailPost rw P Q (h12 tailPost rw P Q h)

theorem MProgRefinesW.bind {W : VDecWorld} {α β : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc pBin : MProg α} {fSrc fBin : α → MProg β}
    (hp : MProgRefinesW W callees ro pSrc pBin)
    (hf : ∀ a, MProgRefinesW W callees ro (fSrc a) (fBin a)) :
    MProgRefinesW W callees ro (pSrc.bind fSrc) (pBin.bind fBin) := by
  intro tailPost rw P Q _ hsrc
  have hpBin := hp tailPost rw P _ (MProgOkW.bind_inv hsrc)
  exact MProgOkW.bind hpBin (fun a rw' => hf a tailPost rw' _ Q MProgOkW.of_wpFrame)

theorem MProgRefinesW.ite {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {c : Bool} {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c = true → MProgRefinesW W callees ro pSrc1 pBin1)
    (hf : c = false → MProgRefinesW W callees ro pSrc2 pBin2) :
    MProgRefinesW W callees ro (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) := by
  cases hc : c
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hf hc
  · simpa only [↓reduceIte] using ht hc

theorem MProgRefinesW.ite_prop {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {c : Prop} [Decidable c] {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c → MProgRefinesW W callees ro pSrc1 pBin1)
    (hf : ¬ c → MProgRefinesW W callees ro pSrc2 pBin2) :
    MProgRefinesW W callees ro (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

/-- Nondeterministic `undef64` continuation congruence for `MProgRefinesW`. -/
theorem sim_undef64_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {kSrc kBin : BitVec 64 → MProg α}
    (hk : ∀ v, MProgRefinesW W callees ro (kSrc v) (kBin v)) :
    MProgRefinesW W callees ro (.undef64 kSrc) (.undef64 kBin) :=
  MProgRefinesW.bind (MProgRefinesW.refl W callees ro MProg.undef64M) hk

/-- Call-continuation congruence for `MProgRefinesW`. -/
theorem sim_call_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {sym : SymId} {args : List Val} {rc : Nat}
    {kSrc kBin : List Val → MProg α}
    (hk : ∀ rv, MProgRefinesW W callees ro (kSrc rv) (kBin rv)) :
    MProgRefinesW W callees ro (.call sym args rc kSrc) (.call sym args rc kBin) :=
  MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.doCall sym args rc)) hk

/-- Indirect-call continuation congruence for `MProgRefinesW`. -/
theorem sim_callIndirect_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {target : BitVec 64} {args : List Val} {rc : Nat}
    {kSrc kBin : List Val → MProg α}
    (hk : ∀ rv, MProgRefinesW W callees ro (kSrc rv) (kBin rv)) :
    MProgRefinesW W callees ro (.callIndirect target args rc kSrc)
      (.callIndirect target args rc kBin) :=
  MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.doCallIndirect target args rc)) hk

/-- Indirect `sret` call continuation congruence for `MProgRefinesW`. -/
theorem sim_callIndirectSret_congrW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {target : BitVec 64} {args : List Val} {rc : Nat}
    {kSrc kBin : List Val → MProg α}
    (hk : ∀ rv, MProgRefinesW W callees ro (kSrc rv) (kBin rv)) :
    MProgRefinesW W callees ro (.callIndirectSret target args rc kSrc)
      (.callIndirectSret target args rc kBin) :=
  MProgRefinesW.bind (MProgRefinesW.refl W callees ro (MProg.doCallIndirectSret target args rc)) hk

/-- Lift any `MProgRefinesW` into `MProgSimW` over `Eq`. -/
theorem MProgRefinesW.to_sim {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {pSrc pBin : MProg α}
    (href : MProgRefinesW W callees ro pSrc pBin) :
    MProgSimW W callees ro Eq pSrc pBin := by
  intro tailPost rwSrc rwBin P Q _ hEq hsrc
  subst hEq
  refine MProgOkW.conseq W.entails_refl ?_ (fun _ => W.entails_refl) (href tailPost rwSrc P _ hsrc)
  intro a rw'
  have h1 : W.Entails (Q a rw')
      (W.sepExists fun rw0 => W.sepConj (W.pure (rw0 = rw')) (Q a rw0)) :=
    W.sepExists_intro rw' (W.pure_sepConj_intro_left rfl W.entails_refl)
  exact W.entails_trans (W.sepConj_mono W.entails_refl (W.sepConj_mono W.entails_refl h1))
    (W.bupd_intro _)

/-- Reflexivity of `MProgSimW` on `Eq`. -/
theorem MProgSimW.refl (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (p : MProg α) :
    MProgSimW W callees ro Eq p p :=
  (MProgRefinesW.refl W callees ro p).to_sim

private theorem sep_frame_r3 (W : VDecWorld) (A B C F : W.Prop_) :
    W.sepConj (W.sepConj A F) (W.sepConj B C) =
      W.sepConj (W.sepConj A (W.sepConj B C)) F := by
  rw [W.sepConj_assoc, W.sepConj_comm F (W.sepConj B C), ← W.sepConj_assoc]

private theorem mprogSimW_ret_refl_aux {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    {m : MProg α} {rwSrc : List RWRegion} {P : W.Prop_} {Q0 : α → List RWRegion → W.Prop_}
    (hsrc : MProgOkW W callees ro tailPost m rwSrc P Q0 tailReclaim) :
    ∀ (a : α) (rwBin : List RWRegion) (Q : α → List RWRegion → W.Prop_),
      m = .ret a →
      Q0 = (fun x rwSrc' => W.sepConj (rwRegionsOwnW W rwSrc')
        (W.sepConj (regionsOwnW W ro) (Q x rwSrc'))) →
      R rwSrc rwBin →
      MProgOkW W callees ro tailPost (.ret a) rwBin P
        (fun x rwBin' => W.sepConj (rwRegionsOwnW W rwBin') (W.sepConj (regionsOwnW W ro)
          (W.sepExists fun rwSrc' => W.sepConj (W.pure (R rwSrc' rwBin')) (Q x rwSrc'))))
        tailReclaim := by
  induction hsrc with
  | @ret a0 rw0 P0 _ hpost =>
      intro a rwBin Q heq hQ hR
      cases heq; subst hQ
      obtain ⟨F, recombine, hsplit, hrec⟩ := hRF.decompose rw0 rwBin hR
      obtain ⟨hR1, hjoin⟩ := hrec rw0
      have hupd : W.Entails
          (W.sepConj (rwRegionsOwnW W rwBin) (W.sepConj (regionsOwnW W ro) P0))
          (W.bupd (W.sepConj (rwRegionsOwnW W (recombine rw0)) (W.sepConj (regionsOwnW W ro)
            (W.sepExists fun rwSrc' =>
              W.sepConj (W.pure (R rwSrc' (recombine rw0))) (Q a0 rwSrc'))))) := by
        have h1 : W.Entails
            (W.sepConj (rwRegionsOwnW W rwBin) (W.sepConj (regionsOwnW W ro) P0))
            (W.sepConj (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) P0)) F) :=
          W.entails_trans (W.sepConj_mono hsplit W.entails_refl)
            (W.entails_of_eq (sep_frame_r3 W _ _ _ _))
        have h2 : W.Entails
            (W.sepConj (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) P0)) F)
            (W.bupd (W.sepConj
              (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) (Q a0 rw0))) F)) :=
          W.entails_trans (W.sepConj_mono hpost W.entails_refl) (W.bupd_frame_r _ _)
        have h3 : W.Entails
            (W.sepConj
              (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) (Q a0 rw0))) F)
            (W.sepConj (rwRegionsOwnW W (recombine rw0)) (W.sepConj (regionsOwnW W ro)
              (W.sepExists fun rwSrc' =>
                W.sepConj (W.pure (R rwSrc' (recombine rw0))) (Q a0 rwSrc')))) := by
          have hp1 := W.entails_of_eq
            (sep_frame_r3 W (rwRegionsOwnW W rw0) (regionsOwnW W ro) (Q a0 rw0) F).symm
          have hj := W.sepConj_mono_left (W.sepConj (regionsOwnW W ro) (Q a0 rw0)) hjoin
          have hex : W.Entails (Q a0 rw0)
              (W.sepExists fun rwSrc' =>
                W.sepConj (W.pure (R rwSrc' (recombine rw0))) (Q a0 rwSrc')) :=
            W.sepExists_intro rw0 (W.pure_sepConj_intro_left hR1 W.entails_refl)
          exact W.entails_trans hp1
            (W.entails_trans hj (W.sepConj_mono W.entails_refl (W.sepConj_mono W.entails_refl hex)))
        exact W.entails_trans h1 (W.entails_trans h2 (W.bupd_mono h3))
      exact MProgOkW.bupd hupd (MProgOkW.ret (W.bupd_intro _))
  | @bupd _ rw0 rw1 P0 P1 _ hupd _ ih =>
      intro a rwBin Q heq hQ hR
      obtain ⟨F, recombine, hsplit, hrec⟩ := hRF.decompose rw0 rwBin hR
      obtain ⟨hR1, hjoin⟩ := hrec rw1
      have hupd' : W.Entails
          (W.sepConj (rwRegionsOwnW W rwBin) (W.sepConj (regionsOwnW W ro) P0))
          (W.bupd (W.sepConj (rwRegionsOwnW W (recombine rw1)) (W.sepConj (regionsOwnW W ro) P1))) := by
        have h1 : W.Entails
            (W.sepConj (rwRegionsOwnW W rwBin) (W.sepConj (regionsOwnW W ro) P0))
            (W.sepConj (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) P0)) F) :=
          W.entails_trans (W.sepConj_mono hsplit W.entails_refl)
            (W.entails_of_eq (sep_frame_r3 W _ _ _ _))
        have h2 : W.Entails
            (W.sepConj (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) P0)) F)
            (W.bupd (W.sepConj
              (W.sepConj (rwRegionsOwnW W rw1) (W.sepConj (regionsOwnW W ro) P1)) F)) :=
          W.entails_trans (W.sepConj_mono hupd W.entails_refl) (W.bupd_frame_r _ _)
        have h3 : W.Entails
            (W.sepConj (W.sepConj (rwRegionsOwnW W rw1) (W.sepConj (regionsOwnW W ro) P1)) F)
            (W.sepConj (rwRegionsOwnW W (recombine rw1)) (W.sepConj (regionsOwnW W ro) P1)) :=
          W.entails_trans
            (W.entails_of_eq (sep_frame_r3 W (rwRegionsOwnW W rw1) (regionsOwnW W ro) P1 F).symm)
            (W.sepConj_mono hjoin W.entails_refl)
        exact W.entails_trans h1 (W.entails_trans h2 (W.bupd_mono h3))
      exact MProgOkW.bupd hupd' (ih a (recombine rw1) Q heq hQ hR1)
  | pure_left _ ih =>
      intro a rwBin Q heq hQ hR
      exact MProgOkW.pure_left (fun hφ => ih hφ a rwBin Q heq hQ hR)
  | exists_left _ ih =>
      intro a rwBin Q heq hQ hR
      exact MProgOkW.exists_left (fun x => ih x a rwBin Q heq hQ hR)
  | materialize_uninit addr len _ ih =>
      intro a rwBin Q heq hQ hR
      exact MProgOkCoreW.materialize_uninit addr len (fun bs hbs => ih bs hbs a rwBin Q heq hQ hR)
  | undef64 _ _ => intro _ _ _ heq _ _; cases heq
  | readMem _ _ _ => intro _ _ _ heq _ _; cases heq
  | readMemPtsTo _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | readMem16 _ _ _ => intro _ _ _ heq _ _; cases heq
  | readMem16PtsTo _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | readMem32 _ _ _ => intro _ _ _ heq _ _; cases heq
  | readMem32PtsTo _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | readMemN _ _ _ => intro _ _ _ heq _ _; cases heq
  | readMemNPtsTo _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | writeMem _ _ _ => intro _ _ _ heq _ _; cases heq
  | readAtomic _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | writeAtomic _ _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | atomicRmwOp _ _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | casOp _ _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | stxrOp _ _ _ _ _ _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | call _ _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | callIndirect _ _ _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | callIndirectSret _ _ _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | tailCall _ _ _ => intro _ _ _ heq _ _; cases heq
  | tailCallIndirect _ _ _ _ => intro _ _ _ heq _ _; cases heq
  | callNoRet _ _ _ => intro _ _ _ heq _ _; cases heq

/-- Return reflexivity of `MProgSimW` for any frame-preserving region relation `R`. -/
theorem MProgSimW.ret_refl {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    (hRF : RegionRelFrameW W R) (a : α) :
    MProgSimW W callees ro R (.ret a) (.ret a) :=
  fun _ _ rwBin _ Q _ hR hsrc => mprogSimW_ret_refl_aux hRF hsrc a rwBin Q rfl rfl hR

/-- Relational composition of two `MProgSimW` simulations. -/
theorem MProgSimW.comp {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R1 R2 : List RWRegion → List RWRegion → Prop} {p1 p2 p3 : MProg α}
    (h12 : MProgSimW W callees ro R1 p1 p2)
    (h23 : MProgSimW W callees ro R2 p2 p3) :
    MProgSimW W callees ro (fun rw1 rw3 => ∃ rw2, R1 rw1 rw2 ∧ R2 rw2 rw3) p1 p3 := by
  intro tailPost rw1 rw3 P Q _ ⟨rw2, hR1, hR2⟩ hp1
  have hp3 := h23 tailPost rw2 rw3 P _ hR2 (h12 tailPost rw1 rw2 P Q hR1 hp1)
  refine MProgOkW.conseq W.entails_refl ?_ (fun _ => W.entails_refl) hp3
  intro a rw3'
  have h1 : W.Entails
      (W.sepExists fun rw2' => W.sepConj (W.pure (R2 rw2' rw3'))
        (W.sepExists fun rw1' => W.sepConj (W.pure (R1 rw1' rw2')) (Q a rw1')))
      (W.sepExists fun rw1' => W.sepConj (W.pure (∃ rw2', R1 rw1' rw2' ∧ R2 rw2' rw3'))
        (Q a rw1')) := by
    apply W.sepExists_elim; intro rw2'
    apply W.pure_sepConj_elim_left; intro h2'
    apply W.sepExists_elim; intro rw1'
    apply W.pure_sepConj_elim_left; intro h1'
    exact W.sepExists_intro rw1' (W.pure_sepConj_intro_left ⟨rw2', h1', h2'⟩ W.entails_refl)
  exact W.entails_trans (W.sepConj_mono W.entails_refl (W.sepConj_mono W.entails_refl h1))
    (W.bupd_intro _)

/-- Transitivity of `MProgSimW` for any reflexive, transitive relation `R`. -/
theorem MProgSimW.trans {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop} {p1 p2 p3 : MProg α}
    (hRrefl : ∀ a, R a a)
    (hRtrans : ∀ a b c, R a b → R b c → R a c)
    (h12 : MProgSimW W callees ro R p1 p2)
    (h23 : MProgSimW W callees ro R p2 p3) :
    MProgSimW W callees ro R p1 p3 := by
  intro tailPost rw1 rw3 P Q _ hR hp1
  have hcomp := MProgSimW.comp h12 h23 tailPost rw1 rw3 P Q ⟨rw1, hRrefl rw1, hR⟩ hp1
  refine MProgOkW.conseq W.entails_refl ?_ (fun _ => W.entails_refl) hcomp
  intro a rw3'
  have hw : W.Entails
      (W.sepExists fun rw1' => W.sepConj (W.pure (∃ rw2', R rw1' rw2' ∧ R rw2' rw3')) (Q a rw1'))
      (W.sepExists fun rw1' => W.sepConj (W.pure (R rw1' rw3')) (Q a rw1')) := by
    apply W.sepExists_elim; intro rw1'
    apply W.pure_sepConj_elim_left; intro ⟨rw2', ha, hb⟩
    exact W.sepExists_intro rw1'
      (W.pure_sepConj_intro_left (hRtrans rw1' rw2' rw3' ha hb) W.entails_refl)
  exact W.entails_trans (W.sepConj_mono W.entails_refl (W.sepConj_mono W.entails_refl hw))
    (W.bupd_intro _)

/-- Sequential bind congruence for `MProgSimW` (holds for any relation `R`). -/
theorem MProgSimW.bind {W : VDecWorld} {α β : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    {pSrc pBin : MProg α} {fSrc fBin : α → MProg β}
    (hp : MProgSimW W callees ro R pSrc pBin)
    (hf : ∀ a, MProgSimW W callees ro R (fSrc a) (fBin a)) :
    MProgSimW W callees ro R (pSrc.bind fSrc) (pBin.bind fBin) := by
  intro tailPost rwSrc rwBin P Q _ hR hsrc
  have hpBin := hp tailPost rwSrc rwBin P _ hR (MProgOkW.bind_inv hsrc)
  refine MProgOkW.bind hpBin ?_
  intro a rwMidBin
  exact MProgOkW.exists_left fun rwMidSrc => MProgOkW.pure_left fun hRMid =>
    hf a tailPost rwMidSrc rwMidBin _ Q hRMid MProgOkW.of_wpFrame

theorem MProgSimW.ite {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    {c : Bool} {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c = true → MProgSimW W callees ro R pSrc1 pBin1)
    (hf : c = false → MProgSimW W callees ro R pSrc2 pBin2) :
    MProgSimW W callees ro R (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) := by
  cases hc : c
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hf hc
  · simpa only [↓reduceIte] using ht hc

theorem MProgSimW.ite_prop {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {R : List RWRegion → List RWRegion → Prop}
    {c : Prop} [Decidable c] {pSrc1 pSrc2 pBin1 pBin2 : MProg α}
    (ht : c → MProgSimW W callees ro R pSrc1 pBin1)
    (hf : ¬ c → MProgSimW W callees ro R pSrc2 pBin2) :
    MProgSimW W callees ro R (if c then pSrc1 else pSrc2) (if c then pBin1 else pBin2) := by
  by_cases hc : c
  · simpa only [hc, ↓reduceIte] using ht hc
  · simpa only [hc, ↓reduceIte] using hf hc

/-- Generic alloca-reclaiming transfer bridge: converts an `MProgOkW` proof for a clean
    alloca-free `pSrc` plus an `MProgSimW` simulation into `pBin` (with prepended `allocas`)
    into an `MProgOkW` proof for `pBin` that reclaims `allocasUninitW W ab allocas 0` on exit. -/
theorem MProgSimW.to_alloca_mprogOkW {W : VDecWorld} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {ab : AllocaId → BitVec 64} {allocas : List Nat}
    {rwIn : List RWRegion} {P : W.Prop_}
    {postFrame : List Val → List RWRegion → W.Prop_}
    {post : List Val → W.Prop_}
    {pSrc pBin : MProg (List Val)}
    (hsrc : MProgOkW W callees ro tailPost pSrc rwIn P
      (fun rv rwSrc' => W.sepConj (rwRegionsOwnW W rwSrc')
        (W.sepConj (regionsOwnW W ro) (postFrame rv rwSrc'))) tailReclaim)
    (hpost : ∀ rv rwSrc',
      W.Entails (W.sepConj (rwRegionsOwnW W rwSrc')
        (W.sepConj (regionsOwnW W ro) (postFrame rv rwSrc')))
        (W.bupd (post rv)))
    (hsim : MProgSimW W callees ro
      (fun rwSrc rwBin =>
        AllocaRegionsMatch ab allocas rwBin ∧ rwBin.drop allocas.length = rwSrc)
      pSrc pBin) :
    MProgOkW W callees ro tailPost pBin
      (allocasToRWRegions ab allocas 0 ++ rwIn) P
      (fun rv _ => W.sepConj (post rv) (allocasUninitW W ab allocas 0))
      tailReclaim := by
  have hR0 : AllocaRegionsMatch ab allocas (allocasToRWRegions ab allocas 0 ++ rwIn) ∧
      (allocasToRWRegions ab allocas 0 ++ rwIn).drop allocas.length = rwIn :=
    ⟨AllocaRegionsMatch_allocasToRWRegions ab allocas rwIn, by simp [allocasToRWRegions_length]⟩
  have hbin := hsim tailPost rwIn (allocasToRWRegions ab allocas 0 ++ rwIn) P postFrame hR0 hsrc
  refine MProgOkW.conseq W.entails_refl ?_ (fun _ => W.entails_refl) hbin
  intro rv rwBin'
  rw [W.sepExists_sepConj_r, W.sepExists_sepConj_r]
  apply W.sepExists_elim; intro rwSrc'
  rw [W.sepConj_left_comm (regionsOwnW W ro) (W.pure _),
      W.sepConj_left_comm (rwRegionsOwnW W rwBin') (W.pure _)]
  apply W.pure_sepConj_elim_left; intro ⟨hm, hd⟩
  have hrec := AllocaRegionsMatch_reclaimW (W := W) hm
  rw [hd] at hrec
  have h2 : W.Entails
      (W.sepConj (rwRegionsOwnW W rwBin') (W.sepConj (regionsOwnW W ro) (postFrame rv rwSrc')))
      (W.bupd (W.sepConj
        (W.sepConj (allocasUninitW W ab allocas 0) (rwRegionsOwnW W rwSrc'))
        (W.sepConj (regionsOwnW W ro) (postFrame rv rwSrc')))) :=
    W.entails_trans (W.sepConj_mono hrec W.entails_refl) (W.bupd_frame_r _ _)
  have h3 : W.Entails
      (W.sepConj (W.sepConj (allocasUninitW W ab allocas 0) (rwRegionsOwnW W rwSrc'))
        (W.sepConj (regionsOwnW W ro) (postFrame rv rwSrc')))
      (W.bupd (W.sepConj (post rv) (allocasUninitW W ab allocas 0))) := by
    have hperm :
        W.sepConj (W.sepConj (allocasUninitW W ab allocas 0) (rwRegionsOwnW W rwSrc'))
          (W.sepConj (regionsOwnW W ro) (postFrame rv rwSrc')) =
        W.sepConj
          (W.sepConj (rwRegionsOwnW W rwSrc') (W.sepConj (regionsOwnW W ro) (postFrame rv rwSrc')))
          (allocasUninitW W ab allocas 0) := by
      rw [W.sepConj_comm (allocasUninitW W ab allocas 0) (rwRegionsOwnW W rwSrc'),
          sep_frame_r3 W]
    rw [hperm]
    exact W.entails_trans (W.sepConj_mono (hpost rv rwSrc') W.entails_refl) (W.bupd_frame_r _ _)
  exact W.entails_trans h2 (W.bupd_bind h3)

/-! ## Architecture-Neutral Compiler-Optimization Transfer Rules (`VDecWorld`) -/

/-! ### 1. Lockstep Loop Simulation (`sim_loop_lockstepW`) -/

/-- Arbitrary-trip-count lockstep simulation for `whilePureCondM` loops over any `W : VDecWorld`. -/
theorem sim_loop_lockstepW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (cond : σ → Bool) (bodySrc bodyBin : σ → MProg σ)
    (hbody : ∀ s, cond s = true → MProgRefinesW W callees ro (bodySrc s) (bodyBin s)) :
    ∀ (fuel : Nat) (s : σ),
      MProgRefinesW W callees ro (whilePureCondM cond bodySrc fuel s)
        (whilePureCondM cond bodyBin fuel s)
  | 0, _ => MProgRefinesW.refl W callees ro .fail
  | fuel + 1, s => by
      simp only [whilePureCondM_succ]
      exact MProgRefinesW.ite
        (fun hcond => MProgRefinesW.bind (hbody s hcond)
          (sim_loop_lockstepW W callees ro cond bodySrc bodyBin hbody fuel))
        (fun _ => MProgRefinesW.refl W callees ro (.ret s))

/-- Arbitrary-trip-count lockstep simulation for effectful-condition `whileM` loops over any
    `W : VDecWorld`. -/
theorem sim_whileM_lockstepW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (condSrc condBin : σ → MProg Bool) (bodySrc bodyBin : σ → MProg σ)
    (hcond : ∀ s, MProgRefinesW W callees ro (condSrc s) (condBin s))
    (hbody : ∀ s, MProgRefinesW W callees ro (bodySrc s) (bodyBin s)) :
    ∀ (fuel : Nat) (s : σ),
      MProgRefinesW W callees ro (whileM condSrc bodySrc fuel s)
        (whileM condBin bodyBin fuel s)
  | 0, _ => MProgRefinesW.refl W callees ro .fail
  | fuel + 1, s => by
      simp only [whileM_succ]
      refine MProgRefinesW.bind (hcond s) fun b => ?_
      cases b
      · simpa only [Bool.false_eq_true, ↓reduceIte] using MProgRefinesW.refl W callees ro (.ret s)
      · simpa only [↓reduceIte] using MProgRefinesW.bind (hbody s)
          (sim_whileM_lockstepW W callees ro condSrc condBin bodySrc bodyBin hcond hbody fuel)

/-- Arbitrary-trip-count lockstep simulation for `forRangeFromM` under `MProgRefinesW`. -/
theorem sim_forRangeFromM_lockstepW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (start count : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, start ≤ i → i < start + count →
      MProgRefinesW W callees ro (bodySrc i s) (bodyBin i s)) :
    ∀ s : σ,
      MProgRefinesW W callees ro (forRangeFromM start count bodySrc s)
        (forRangeFromM start count bodyBin s) := by
  induction count generalizing start with
  | zero => intro s; exact MProgRefinesW.refl W callees ro (.ret s)
  | succ count ih =>
      intro s
      simp only [forRangeFromM_succ]
      exact MProgRefinesW.bind (hbody start s (Nat.le_refl _) (by omega))
        (ih (start + 1) (fun i t hlo hhi => hbody i t (by omega) (by omega)))

/-- Arbitrary-trip-count lockstep simulation for `forRangeM` under `MProgRefinesW`. -/
theorem sim_forRangeM_lockstepW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (n : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, i < n → MProgRefinesW W callees ro (bodySrc i s) (bodyBin i s))
    (s : σ) :
    MProgRefinesW W callees ro (forRangeM n bodySrc s) (forRangeM n bodyBin s) :=
  sim_forRangeFromM_lockstepW W callees ro 0 n bodySrc bodyBin
    (fun i t _ hhi => hbody i t (by omega)) s

/-- Arbitrary-trip-count lockstep simulation for `forRangeFromM` under relational `MProgSimW`. -/
theorem sim_forRangeFromM_lockstep_relW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    (start count : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, start ≤ i → i < start + count →
      MProgSimW W callees ro R (bodySrc i s) (bodyBin i s)) :
    ∀ s : σ,
      MProgSimW W callees ro R (forRangeFromM start count bodySrc s)
        (forRangeFromM start count bodyBin s) := by
  induction count generalizing start with
  | zero => intro s; exact MProgSimW.ret_refl hRF s
  | succ count ih =>
      intro s
      simp only [forRangeFromM_succ]
      exact MProgSimW.bind (hbody start s (Nat.le_refl _) (by omega))
        (ih (start + 1) (fun i t hlo hhi => hbody i t (by omega) (by omega)))

/-- Arbitrary-trip-count lockstep simulation for `forRangeM` under relational `MProgSimW`. -/
theorem sim_forRangeM_lockstep_relW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    (n : Nat) (bodySrc bodyBin : Nat → σ → MProg σ)
    (hbody : ∀ i s, i < n → MProgSimW W callees ro R (bodySrc i s) (bodyBin i s))
    (s : σ) :
    MProgSimW W callees ro R (forRangeM n bodySrc s) (forRangeM n bodyBin s) :=
  sim_forRangeFromM_lockstep_relW W callees ro hRF 0 n bodySrc bodyBin
    (fun i t _ hhi => hbody i t (by omega)) s

/-! ### 2. Arbitrary-Trip-Count `k`-Way Loop Unrolling (`forRangeM_unroll_k`, `sim_loop_unroll_kW`) -/

/-- Chunking law for `forRangeFromM`: `q * k` steps equal `q` iterations of `k`-step chunks. -/
theorem forRangeFromM_mul {σ : Type} :
    ∀ (q k start : Nat) (body : Nat → σ → MProg σ) (s : σ),
      forRangeFromM start (q * k) body s =
        forRangeM q (fun i st => forRangeFromM (start + i * k) k body st) s
  | 0, k, start, body, s => by simp [forRangeM]
  | q + 1, k, start, body, s => by
      have hmul : (q + 1) * k = k + q * k := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hmul, forRangeFromM_add k (q * k) start body s]
      simp only [forRangeM, forRangeFromM_succ, Nat.zero_mul, Nat.add_zero]
      congr 1; funext s'
      rw [forRangeFromM_mul q k (start + k) body s']
      simp only [forRangeM]
      have hshift := forRangeFromM_shift 0 1 q
        (fun i st => forRangeFromM (start + i * k) k body st) s'
      simp only [Nat.zero_add] at hshift
      rw [hshift]
      congr 1; funext i st
      have hidx : start + k + i * k = start + (i + 1) * k := by rw [Nat.succ_mul]; omega
      rw [hidx]

/-- Exact arbitrary-trip-count `k`-way unrolling equality for `forRangeFromM`:
    `forRangeFromM start n body s` equals `n / k` chunks of `k` steps followed by `n % k`
    remainder epilogue steps. -/
theorem forRangeFromM_unroll_k {σ : Type} (start n k : Nat)
    (body : Nat → σ → MProg σ) (s : σ) :
    forRangeFromM start n body s =
      (forRangeM (n / k) (fun q st => forRangeFromM (start + q * k) k body st) s).bind
        (forRangeFromM (start + (n / k) * k) (n % k) body) := by
  have hdiv : (n / k) * k + n % k = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n k
  have h1 := forRangeFromM_add ((n / k) * k) (n % k) start body s
  rw [hdiv, forRangeFromM_mul (n / k) k start body s] at h1
  exact h1

/-- Exact arbitrary-trip-count `k`-way unrolling equality for `forRangeM`. -/
theorem forRangeM_unroll_k {σ : Type} (n k : Nat)
    (body : Nat → σ → MProg σ) (s : σ) :
    forRangeM n body s =
      (forRangeM (n / k) (fun q st => forRangeFromM (q * k) k body st) s).bind
        (forRangeFromM ((n / k) * k) (n % k) body) := by
  simpa only [forRangeM, Nat.zero_add] using forRangeFromM_unroll_k 0 n k body s

/-- Exact arbitrary-trip-count `k`-way unrolling equality for `repeatM`. -/
theorem repeatM_unroll_k {σ : Type} (n k : Nat) (step : σ → MProg σ) (s : σ) :
    repeatM n step s =
      (repeatM (n / k) (repeatM k step) s).bind (repeatM (n % k) step) := by
  have h := forRangeM_unroll_k n k (fun _ t => step t) s
  rw [forRangeM, forRangeFromM_const] at h
  have hchunk : (fun q st => forRangeFromM (q * k) k (fun _ t => step t) st) =
      (fun _ st => repeatM k step st) := by
    funext q st; exact forRangeFromM_const step (q * k) k st
  have hepi : forRangeFromM ((n / k) * k) (n % k) (fun _ t => step t) = repeatM (n % k) step := by
    funext st; exact forRangeFromM_const step ((n / k) * k) (n % k) st
  rw [hchunk, hepi, forRangeM, forRangeFromM_const] at h
  exact h

/-- Compiler-optimization transfer for arbitrary-trip-count `k`-way loop unrolling over any
    `W : VDecWorld`. -/
theorem sim_loop_unroll_kW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (start n k : Nat)
    (bodySrc : Nat → σ → MProg σ)
    (chunkBin : Nat → σ → MProg σ)
    (epilogueBin : σ → MProg σ)
    (hchunk : ∀ q st, q < n / k →
      MProgRefinesW W callees ro (forRangeFromM (start + q * k) k bodySrc st) (chunkBin q st))
    (hepi : ∀ st,
      MProgRefinesW W callees ro
        (forRangeFromM (start + (n / k) * k) (n % k) bodySrc st) (epilogueBin st))
    (s : σ) :
    MProgRefinesW W callees ro
      (forRangeFromM start n bodySrc s)
      ((forRangeM (n / k) chunkBin s).bind epilogueBin) := by
  rw [forRangeFromM_unroll_k start n k bodySrc s]
  exact MProgRefinesW.bind
    (sim_forRangeM_lockstepW W callees ro (n / k)
      (fun q st => forRangeFromM (start + q * k) k bodySrc st) chunkBin hchunk s)
    hepi

/-- Relational (`MProgSimW`) variant of `sim_loop_unroll_kW` for any frame-preserving relation `R`. -/
theorem sim_loop_unroll_k_relW (W : VDecWorld) {σ : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) {R : List RWRegion → List RWRegion → Prop} (hRF : RegionRelFrameW W R)
    (start n k : Nat)
    (bodySrc : Nat → σ → MProg σ)
    (chunkBin : Nat → σ → MProg σ)
    (epilogueBin : σ → MProg σ)
    (hchunk : ∀ q st, q < n / k →
      MProgSimW W callees ro R (forRangeFromM (start + q * k) k bodySrc st) (chunkBin q st))
    (hepi : ∀ st,
      MProgSimW W callees ro R
        (forRangeFromM (start + (n / k) * k) (n % k) bodySrc st) (epilogueBin st))
    (s : σ) :
    MProgSimW W callees ro R
      (forRangeFromM start n bodySrc s)
      ((forRangeM (n / k) chunkBin s).bind epilogueBin) := by
  rw [forRangeFromM_unroll_k start n k bodySrc s]
  exact MProgSimW.bind
    (sim_forRangeM_lockstep_relW W callees ro hRF (n / k)
      (fun q st => forRangeFromM (start + q * k) k bodySrc st) chunkBin hchunk s)
    hepi

/-! #### Pure / Option Versions on `VDec.High.forRange` & `VDec.High.forRangePure` -/

/-- Splitting law for `VDec.High.forRange`. -/
theorem forRange_add {σ : Type _} (m : Nat) :
    ∀ (n : Nat) (body : Nat → σ → Option σ) (s : σ),
      forRange (m + n) body s =
        (forRange m body s).bind (forRange n (fun j t => body (m + j) t))
  | 0, body, s => by
      simp only [Nat.add_zero]
      cases forRange m body s <;> rfl
  | n + 1, body, s => by
      have h1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [h1, forRange_succ, forRange_add m n body s]
      cases forRange m body s with
      | none => rfl
      | some s' => simp only [Option.bind_some, forRange_succ]

/-- Chunking law for `VDec.High.forRange`. -/
theorem forRange_mul {σ : Type _} :
    ∀ (q k : Nat) (body : Nat → σ → Option σ) (s : σ),
      forRange (q * k) body s =
        forRange q (fun i st => forRange k (fun j t => body (i * k + j) t) st) s
  | 0, _, _, _ => by simp [forRange_zero]
  | q + 1, k, body, s => by
      rw [Nat.succ_mul, forRange_add (q * k) k body s, forRange_mul q k body s, forRange_succ]

/-- Exact arbitrary-trip-count `k`-way unrolling equality for `VDec.High.forRange`. -/
theorem forRange_unroll_k {σ : Type _} (n k : Nat)
    (body : Nat → σ → Option σ) (s : σ) :
    forRange n body s =
      (forRange (n / k) (fun q st => forRange k (fun j t => body (q * k + j) t) st) s).bind
        (forRange (n % k) (fun j t => body ((n / k) * k + j) t)) := by
  have hdiv : (n / k) * k + n % k = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n k
  have h1 := forRange_add ((n / k) * k) (n % k) body s
  rw [hdiv, forRange_mul (n / k) k body s] at h1
  exact h1

/-- Splitting law for `VDec.High.forRangePure`. -/
theorem forRangePure_add {σ : Type _} (m : Nat) :
    ∀ (n : Nat) (body : Nat → σ → σ) (s : σ),
      forRangePure (m + n) body s =
        forRangePure n (fun j t => body (m + j) t) (forRangePure m body s)
  | 0, _, _ => rfl
  | n + 1, body, s => by
      have h1 : m + (n + 1) = (m + n) + 1 := by omega
      rw [h1, forRangePure_succ, forRangePure_succ, forRangePure_add m n body s]

/-- Chunking law for `VDec.High.forRangePure`. -/
theorem forRangePure_mul {σ : Type _} :
    ∀ (q k : Nat) (body : Nat → σ → σ) (s : σ),
      forRangePure (q * k) body s =
        forRangePure q (fun i st => forRangePure k (fun j t => body (i * k + j) t) st) s
  | 0, _, _, _ => by simp [forRangePure_zero]
  | q + 1, k, body, s => by
      rw [Nat.succ_mul, forRangePure_add (q * k) k body s, forRangePure_mul q k body s,
        forRangePure_succ]

/-- Exact arbitrary-trip-count `k`-way unrolling equality for `VDec.High.forRangePure`. -/
theorem forRangePure_unroll_k {σ : Type _} (n k : Nat)
    (body : Nat → σ → σ) (s : σ) :
    forRangePure n body s =
      forRangePure (n % k) (fun j t => body ((n / k) * k + j) t)
        (forRangePure (n / k) (fun q st => forRangePure k (fun j t => body (q * k + j) t) st) s) := by
  have hdiv : (n / k) * k + n % k = n := by rw [Nat.mul_comm]; exact Nat.div_add_mod n k
  have h1 := forRangePure_add ((n / k) * k) (n % k) body s
  rw [hdiv, forRangePure_mul (n / k) k body s] at h1
  exact h1

/-! ### 3. Loop-Invariant Code Motion (`sim_licm_hoistW`) -/

/-- Eliminating a redundant read from a read-only region `ro` refines the unhoisted read over any
    `W : VDecWorld`. -/
theorem sim_readMem_ro_elimW (W : VDecWorld) {α : Type}
    (callees : CalleeEnvW W) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (k : List (BitVec 8) → MProg α)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    MProgRefinesW W callees ro ((MProg.load addr w).bind k) (k bs) := by
  intro tailPost rw P Q _ hsrc
  simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind] at hsrc
  exact MProgOkW.readMem_ro_elim hro hsrc

/-- Eliminating repeated read-only loads inside `forRangeFromM` once `bs` is known from `ro`. -/
theorem sim_licm_hoist_forRangeFromM_elimW (W : VDecWorld) {σ : Type}
    (callees : CalleeEnvW W) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (start count : Nat) (step : List (BitVec 8) → Nat → σ → MProg σ) (s : σ)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    MProgRefinesW W callees ro
      (forRangeFromM start count (fun i st => (MProg.load addr w).bind (fun v => step v i st)) s)
      (forRangeFromM start count (step bs) s) :=
  sim_forRangeFromM_lockstepW W callees ro start count
    (fun i st => (MProg.load addr w).bind (fun v => step v i st))
    (step bs)
    (fun i st _ _ => sim_readMem_ro_elimW W callees ro addr w bs (fun v => step v i st) hro) s

/-- Unconditional `MProgRefinesW` LICM hoisting rule for a non-empty `forRangeFromM` loop. -/
theorem sim_licm_hoistW (W : VDecWorld) {σ : Type}
    (callees : CalleeEnvW W) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (start count : Nat) (hpos : 0 < count)
    (step : List (BitVec 8) → Nat → σ → MProg σ) (s : σ)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs) :
    MProgRefinesW W callees ro
      (forRangeFromM start count (fun i st => (MProg.load addr w).bind (fun v => step v i st)) s)
      ((MProg.load addr w).bind (fun v => forRangeFromM start count (step v) s)) := by
  cases count with
  | zero => omega
  | succ c =>
      intro tailPost rw P Q _ hsrc
      simp only [forRangeFromM_succ, MProg.load, MProg.readMem_bind, MProg.ret_bind] at hsrc ⊢
      refine mprogOkW_readMem_ro_step_aux hsrc addr w _ bs _ rfl hro ?_
      intro rw0 P0 hread hcont
      have href := MProgRefinesW.bind (MProgRefinesW.refl W callees ro (step bs start s))
        (fun s1 => sim_licm_hoist_forRangeFromM_elimW W callees ro addr w bs (start + 1) c step s1 hro)
      exact MProgOkW.readMem hread (href tailPost rw0 P0 Q hcont)

/-- Hoisting a read-only `MProg.load addr w` before an arbitrary `forRangeFromM` loop (including
    `count = 0`) whenever `addr` is readable on entry (`readStateMem ... = some bs`). -/
theorem MProgOkW.licm_hoist_forRangeFromM {W : VDecWorld} {σ : Type}
    {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    {start count : Nat} {step : List (BitVec 8) → Nat → σ → MProg σ} {s : σ}
    {rw : List RWRegion} {P : W.Prop_} {Q : σ → List RWRegion → W.Prop_}
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs)
    (hsrc : MProgOkW W callees ro tailPost
      (forRangeFromM start count (fun i st => (MProg.load addr w).bind (fun v => step v i st)) s)
      rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost
      ((MProg.load addr w).bind (fun v => forRangeFromM start count (step v) s))
      rw P Q tailReclaim := by
  simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind]
  exact MProgOkW.readMem hread
    (sim_licm_hoist_forRangeFromM_elimW W callees ro addr w bs start count step s hro
      tailPost rw P Q hsrc)

/-- Eliminating repeated read-only loads inside a `whilePureCondM` loop over `W : VDecWorld`. -/
theorem sim_licm_hoist_whilePureCondM_elimW (W : VDecWorld) {σ : Type}
    (callees : CalleeEnvW W) (ro : List SepRegion)
    (addr : BitVec 64) (w : MemWidth) (bs : List (BitVec 8))
    (cond : σ → Bool) (step : List (BitVec 8) → σ → MProg σ)
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (fuel : Nat) (s : σ) :
    MProgRefinesW W callees ro
      (whilePureCondM cond (fun st => (MProg.load addr w).bind (fun v => step v st)) fuel s)
      (whilePureCondM cond (step bs) fuel s) :=
  sim_loop_lockstepW W callees ro cond
    (fun st => (MProg.load addr w).bind (fun v => step v st)) (step bs)
    (fun st _ => sim_readMem_ro_elimW W callees ro addr w bs (fun v => step v st) hro) fuel s

/-- Hoisting a read-only `MProg.load addr w` before a `whilePureCondM` loop over `W : VDecWorld`. -/
theorem MProgOkW.licm_hoist_whilePureCondM {W : VDecWorld} {σ : Type}
    {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    {cond : σ → Bool} {step : List (BitVec 8) → σ → MProg σ} {fuel : Nat} {s : σ}
    {rw : List RWRegion} {P : W.Prop_} {Q : σ → List RWRegion → W.Prop_}
    (hro : readMemRegions (sepRegionsToMem ro) addr w = some bs)
    (hread : readStateMem (sepRegionsToMem ro) rw addr w = some bs)
    (hsrc : MProgOkW W callees ro tailPost
      (whilePureCondM cond (fun st => (MProg.load addr w).bind (fun v => step v st)) fuel s)
      rw P Q tailReclaim) :
    MProgOkW W callees ro tailPost
      ((MProg.load addr w).bind (fun v => whilePureCondM cond (step v) fuel s))
      rw P Q tailReclaim := by
  simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind]
  exact MProgOkW.readMem hread
    (sim_licm_hoist_whilePureCondM_elimW W callees ro addr w bs cond step hro fuel s
      tailPost rw P Q hsrc)

/-- Hoisting a load from an unmodified `rw` (or `ro`) region before `forRangeFromM` over any
    `W : VDecWorld`. -/
theorem MProgOkW.licm_hoist_rw_forRangeFromM {W : VDecWorld} {σ : Type}
    {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_}
    {addr : BitVec 64} {w : MemWidth} {bs : List (BitVec 8)}
    {start count : Nat} {step : List (BitVec 8) → Nat → σ → MProg σ}
    (Inv : Nat → σ → List RWRegion → W.Prop_)
    {s : σ} {rw : List RWRegion}
    (hread0 : readStateMem (sepRegionsToMem ro) rw addr w = some bs)
    (hstep : ∀ i st rw0, start ≤ i → i < start + count →
      readStateMem (sepRegionsToMem ro) rw0 addr w = some bs →
      MProgOkW W callees ro tailPost (step bs i st) rw0 (Inv i st rw0)
        (fun st' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
          (W.sepConj (W.pure (readStateMem (sepRegionsToMem ro) rw' addr w = some bs))
            (Inv (i + 1) st' rw'))))) :
    MProgOkW W callees ro tailPost
      ((MProg.load addr w).bind (fun v => forRangeFromM start count (step v) s)) rw (Inv start s rw)
      (fun s' rw' => W.sepConj (rwRegionsOwnW W rw') (W.sepConj (regionsOwnW W ro)
        (Inv (start + count) s' rw'))) := by
  simp only [MProg.load, MProg.readMem_bind, MProg.ret_bind]
  apply MProgOkW.readMem hread0
  have hinv := MProgOkW.forRangeFromM_inv start count (step bs)
    (fun i st rw0 => W.sepConj (W.pure (readStateMem (sepRegionsToMem ro) rw0 addr w = some bs))
      (Inv i st rw0))
    (fun i st rw0 hlo hhi => MProgOkW.pure_left (fun hr => hstep i st rw0 hlo hhi hr))
    (s := s) (rw := rw)
  refine MProgOkW.conseq ?_ ?_ (fun _ => W.entails_refl) hinv
  · exact W.pure_sepConj_intro_left hread0 W.entails_refl
  · intro s' rw'
    rw [W.sepConj_left_comm (regionsOwnW W ro) (W.pure _),
        W.sepConj_left_comm (rwRegionsOwnW W rw') (W.pure _)]
    exact W.pure_sepConj_elim_left (fun _ => W.bupd_intro _)

/-! ### 4. Callee Inlining & Monomorphization Transfer (`MProgOkW.inline_callee`, `sim_inline_calleeW`) -/

private theorem mprogOkW_noTail_weaken {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {m : MProg α} {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro (fun _ => W.pure False) m rw P Q (some (W.pure False))) :
    MProgOkW W callees ro tailPost m rw P Q tailReclaim := by
  have htr : ∀ (pre R : W.Prop_),
      W.Entails (tailPreWithW W pre R (some (W.pure False)))
        (tailPreWithW W pre R tailReclaim) := fun pre R => by
    simp only [tailPreWithW]
    rw [W.sepConj_left_comm pre (W.pure False) R]
    exact W.pure_false_sepConj_elim _ _
  induction hok with
  | ret hpost => exact MProgOkCoreW.ret hpost
  | undef64 _ ih => exact MProgOkCoreW.undef64 ih
  | readMem hread _ ih => exact MProgOkCoreW.readMem hread ih
  | readMemPtsTo hlen hpre _ ih => exact MProgOkCoreW.readMemPtsTo hlen hpre ih
  | readMem16 hread _ ih => exact MProgOkCoreW.readMem16 hread ih
  | readMem16PtsTo hlen hpre _ ih => exact MProgOkCoreW.readMem16PtsTo hlen hpre ih
  | readMem32 hread _ ih => exact MProgOkCoreW.readMem32 hread ih
  | readMem32PtsTo hlen hpre _ ih => exact MProgOkCoreW.readMem32PtsTo hlen hpre ih
  | readMemN hread _ ih => exact MProgOkCoreW.readMemN hread ih
  | readMemNPtsTo hlen hpre _ ih => exact MProgOkCoreW.readMemNPtsTo hlen hpre ih
  | writeMem hwrite _ ih => exact MProgOkCoreW.writeMem hwrite ih
  | readAtomic hal hread _ ih => exact MProgOkCoreW.readAtomic hal hread ih
  | writeAtomic hal hlen hwrite _ ih => exact MProgOkCoreW.writeAtomic hal hlen hwrite ih
  | atomicRmwOp hal hread hwrite _ ih => exact MProgOkCoreW.atomicRmwOp hal hread hwrite ih
  | casOp hal hread hwrite _ ih => exact MProgOkCoreW.casOp hal hread hwrite ih
  | stxrOp hal hlen hread hwrite hfuel _ _ ihS ihF =>
      exact MProgOkCoreW.stxrOp hal hlen hread hwrite hfuel ihS ihF
  | call hcall hpre hpost _ ih => exact MProgOkCoreW.call hcall hpre hpost ih
  | callIndirect hcall hsret hpre hpost _ ih =>
      exact MProgOkCoreW.callIndirect hcall hsret hpre hpost ih
  | callIndirectSret hcall hsret hpre hpost _ ih =>
      exact MProgOkCoreW.callIndirectSret hcall hsret hpre hpost ih
  | tailCall hcall hpre hret =>
      exact MProgOkCoreW.tailCall hcall (W.entails_trans hpre (W.bupd_mono (htr _ _)))
        (fun rv => W.entails_trans (hret rv) (W.bupd_mono (W.false_elim _)))
  | tailCallIndirect hcall hsret hpre hret =>
      exact MProgOkCoreW.tailCallIndirect hcall hsret
        (W.entails_trans hpre (W.bupd_mono (htr _ _)))
        (fun rv => W.entails_trans (hret rv) (W.bupd_mono (W.false_elim _)))
  | callNoRet hcall hpre hfalse => exact MProgOkCoreW.callNoRet hcall hpre hfalse
  | bupd hupd _ ih => exact MProgOkCoreW.bupd hupd ih
  | pure_left _ ih => exact MProgOkCoreW.pure_left ih
  | exists_left _ ih => exact MProgOkCoreW.exists_left ih
  | materialize_uninit addr len _ ih => exact MProgOkCoreW.materialize_uninit addr len ih

/-- Direct `MProgOkW` callee-inlining rule over any `W : VDecWorld`. -/
theorem MProgOkW.inline_callee {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {args : List Val} {rc : Nat} {bodyInlined : MProg (List Val)} {k : List Val → MProg α}
    {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {R : W.Prop_}
    {rwOf : List Val → List RWRegion} {pOf : List Val → W.Prop_}
    (hbody : MProgOkW W callees ro (fun _ => W.pure False) bodyInlined rw P
      (fun rv _ => W.sepConj
        (W.pure (rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x))
        (W.sepConj (spec.post args rv) R)) (some (W.pure False)))
    (hpost : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      W.Entails (W.sepConj (spec.post args rv) R)
        (W.bupd (W.sepConj (rwRegionsOwnW W (rwOf rv)) (W.sepConj (regionsOwnW W ro) (pOf rv)))))
    (hk : ∀ rv : List Val, rv.length = rc → (∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x) →
      MProgOkW W callees ro tailPost (k rv) (rwOf rv) (pOf rv) Q tailReclaim) :
    MProgOkW W callees ro tailPost (bodyInlined.bind k) rw P Q tailReclaim := by
  have hbody' := mprogOkW_noTail_weaken (tailPost := tailPost) (tailReclaim := tailReclaim) hbody
  refine MProgOkW.bind_repack
    (rwOf := rwOf)
    (pOf := fun rv => W.sepConj
      (W.pure (rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x)) (pOf rv))
    hbody' ?_ (fun rv => MProgOkW.pure_left fun ⟨hlen, hi64⟩ => hk rv hlen hi64)
  intro rv _
  apply W.pure_sepConj_elim_left
  intro ⟨hlen, hi64⟩
  have h2 : W.Entails
      (W.sepConj (rwRegionsOwnW W (rwOf rv)) (W.sepConj (regionsOwnW W ro) (pOf rv)))
      (W.sepConj (rwRegionsOwnW W (rwOf rv)) (W.sepConj (regionsOwnW W ro)
        (W.sepConj (W.pure (rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x)) (pOf rv)))) :=
    W.sepConj_mono W.entails_refl
      (W.sepConj_mono W.entails_refl (W.pure_sepConj_intro_left ⟨hlen, hi64⟩ W.entails_refl))
  exact W.entails_trans (hpost rv hlen hi64) (W.bupd_mono h2)

private theorem sim_inline_callee_auxW {W : VDecWorld} {α : Type} {callees : CalleeEnvW W}
    {ro : List SepRegion} {tailPost : List Val → W.Prop_} {tailReclaim : Option W.Prop_}
    {m : MProg α} {rw : List RWRegion} {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hok : MProgOkW W callees ro tailPost m rw P Q tailReclaim) :
    ∀ (sym : SymId) (args : List Val) (rc : Nat)
      (bodyInlined : MProg (List Val)) (k : List Val → MProg α),
      m = .call sym args rc k →
      (∀ (spec : IRCallSpecW W) (rw0 : List RWRegion) (P0 R : W.Prop_),
        callees.hasCall sym spec →
        W.Entails (W.sepConj (rwRegionsOwnW W rw0) (W.sepConj (regionsOwnW W ro) P0))
          (W.bupd (W.sepConj (spec.pre args) R)) →
        MProgOkW W callees ro (fun _ => W.pure False) bodyInlined rw0 P0
          (fun rv _ => W.sepConj
            (W.pure (rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x))
            (W.sepConj (spec.post args rv) R)) (some (W.pure False))) →
      MProgOkW W callees ro tailPost (bodyInlined.bind k) rw P Q tailReclaim := by
  induction hok with
  | call hcall hpre hpost hk _ =>
      intro sym args rc bodyInlined k heq hbody
      cases heq
      exact MProgOkW.inline_callee (hbody _ _ _ _ hcall hpre) hpost hk
  | bupd hupd _ ih =>
      intro sym args rc bodyInlined k heq hbody
      exact MProgOkCoreW.bupd hupd (ih sym args rc bodyInlined k heq hbody)
  | pure_left _ ih =>
      intro sym args rc bodyInlined k heq hbody
      exact MProgOkCoreW.pure_left (fun hφ => ih hφ sym args rc bodyInlined k heq hbody)
  | exists_left _ ih =>
      intro sym args rc bodyInlined k heq hbody
      exact MProgOkCoreW.exists_left (fun x => ih x sym args rc bodyInlined k heq hbody)
  | materialize_uninit addr len _ ih =>
      intro sym args rc bodyInlined k heq hbody
      exact MProgOkCoreW.materialize_uninit addr len
        (fun bs hbs => ih bs hbs sym args rc bodyInlined k heq hbody)
  | ret _ => intro _ _ _ _ _ heq _; cases heq
  | undef64 _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMem _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMemPtsTo _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMem16 _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMem16PtsTo _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMem32 _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMem32PtsTo _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMemN _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readMemNPtsTo _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | writeMem _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | readAtomic _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | writeAtomic _ _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | atomicRmwOp _ _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | casOp _ _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | stxrOp _ _ _ _ _ _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | callIndirect _ _ _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | callIndirectSret _ _ _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | tailCall _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | tailCallIndirect _ _ _ _ => intro _ _ _ _ _ heq _; cases heq
  | callNoRet _ _ _ => intro _ _ _ _ _ heq _; cases heq

/-- Callee inlining / monomorphization refinement rule over any `W : VDecWorld`. -/
theorem sim_inline_calleeW (W : VDecWorld) {α : Type} (callees : CalleeEnvW W)
    (ro : List SepRegion) (sym : SymId) (args : List Val) (rc : Nat)
    (bodyInlined : MProg (List Val)) (k : List Val → MProg α)
    (hbody : ∀ (spec : IRCallSpecW W) (rw : List RWRegion) (P R : W.Prop_),
      callees.hasCall sym spec →
      W.Entails (W.sepConj (rwRegionsOwnW W rw) (W.sepConj (regionsOwnW W ro) P))
        (W.bupd (W.sepConj (spec.pre args) R)) →
      MProgOkW W callees ro (fun _ => W.pure False) bodyInlined rw P
        (fun rv _ => W.sepConj
          (W.pure (rv.length = rc ∧ ∀ v ∈ rv, ∃ x : BitVec 64, v = .i64 x))
          (W.sepConj (spec.post args rv) R)) (some (W.pure False))) :
    MProgRefinesW W callees ro (.call sym args rc k) (bodyInlined.bind k) :=
  fun _ _ _ _ _ hsrc => sim_inline_callee_auxW hsrc sym args rc bodyInlined k rfl hbody

/-- Pure call-free refinement for `evalMProgPure` supporting an extra leading stack-alloca prefix
    `rwPrefix` on the binary side. -/
@[expose] def MProgPureRefines {α : Type} (ro : List ReadRegion) (rwPrefix : List RWRegion)
    (pSrc pBin : MProg α) : Prop :=
  ∀ (rwIn : List RWRegion) (a : α) (rwOut : List RWRegion),
    evalMProgPure ro pSrc rwIn = some (a, rwOut) →
    ∃ rwAllOut : List RWRegion,
      evalMProgPure ro pBin (rwPrefix ++ rwIn) = some (a, rwAllOut) ∧
      rwAllOut.drop rwPrefix.length = rwOut

end VDec.Transfer
