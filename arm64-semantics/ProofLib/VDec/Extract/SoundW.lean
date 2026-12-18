/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.Pure
public import ProofLib.VDec.IR.WPGeneric

/-!
# World-Parametric Soundness of `VDec.Extract.Pure` (`VDec.Extract.SoundW`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Connects the pure / read-only `LowIR` evaluator (`evalPureOps`, `evalPureFuel`,
  `evalPure`) directly to `VDec.IR.wpOpsW` and `VDec.IR.IRReachesW` over any separation-logic
  world `W : VDecWorld`.
-/

public section

set_option autoImplicit false

namespace VDec.Extract

open AsmCore AtomSep VDec.IR

/-- Separating conjunction of read-only byte-slice ownership over `W : VDecWorld`. -/
@[expose] def regionsOwnW (W : VDecWorld) : List SepRegion → W.Prop_
  | [] => W.emp
  | (base, dq, bs) :: rest => W.sepConj (W.ptsTo base dq bs) (regionsOwnW W rest)

private theorem addr_eq_base_add_sub_toNatW (base addr : BitVec 64) :
    addr = base + BitVec.ofNat 64 (addr - base).toNat := by
  have h1 : BitVec.ofNat 64 (addr - base).toNat = addr - base := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_ofNat]
  rw [h1, BitVec.add_comm, BitVec.sub_add_cancel]

/-- Every successful read from `readMemRegions` can be focused out of `regionsOwnW W` and
    restored unchanged. -/
theorem readMemRegions_soundW {W : VDecWorld} {regs : List SepRegion} {addr : BitVec 64}
    {w : MemWidth} {slice : List (BitVec 8)}
    (hread : readMemRegions (sepRegionsToMem regs) addr w = some slice) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      slice.length = w.bytes ∧
      W.Entails (regionsOwnW W regs) (W.sepConj (W.ptsTo addr dq slice) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr dq slice) R) (regionsOwnW W regs) := by
  induction regs with
  | nil => simp [sepRegionsToMem, readMemRegions] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, dq, bs⟩
      simp only [sepRegionsToMem, List.map_cons, readMemRegions] at hread
      by_cases hcond : decide ((addr - base).toNat + w.bytes ≤ bs.length) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hread
        have hbnd : (addr - base).toNat + w.bytes ≤ bs.length := of_decide_eq_true hcond
        subst hread
        have hlen : (AtomSep.Pure.readSlice bs (addr - base).toNat w.bytes).length = w.bytes :=
          AtomSep.Pure.readSlice_length hbnd
        obtain ⟨Rsub, hfwd, hbwd⟩ :=
          W.ptsTo_focus (dq := dq) (addr_eq_base_add_sub_toNatW base addr) hbnd
        refine ⟨dq, W.sepConj Rsub (regionsOwnW W rest), hlen, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.sepConj_mono_left _ hfwd)
            (W.entails_of_eq (W.sepConj_assoc _ _ _))
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
            (W.sepConj_mono_left _ hbwd)
      · have hcond' : decide ((addr - base).toNat + w.bytes ≤ bs.length) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hread
        rcases ih hread with ⟨dq', R', hlen, hfwd, hbwd⟩
        refine ⟨dq', W.sepConj (W.ptsTo base dq bs) R', hlen, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.sepConj_mono_right _ hfwd)
            (W.entails_of_eq (W.sepConj_left_comm _ _ _))
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
            (W.sepConj_mono_right _ hbwd)

/-- Every successful 16-byte read from `readMemRegions16` focuses two adjacent 8-byte slices
    under a single fractional permission `dq` out of `regionsOwnW W` and restores unchanged. -/
theorem readMemRegions16_soundW {W : VDecWorld} {regs : List SepRegion} {addr : BitVec 64}
    {slice : List (BitVec 8)}
    (hread : readMemRegions16 (sepRegionsToMem regs) addr = some slice) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      (slice.take 8).length = 8 ∧
      (slice.drop 8).length = 8 ∧
      W.Entails (regionsOwnW W regs)
        (W.sepConj (W.ptsTo addr dq (slice.take 8))
          (W.sepConj (W.ptsTo (addr + 8#64) dq (slice.drop 8)) R)) ∧
      W.Entails
        (W.sepConj (W.ptsTo addr dq (slice.take 8))
          (W.sepConj (W.ptsTo (addr + 8#64) dq (slice.drop 8)) R))
        (regionsOwnW W regs) := by
  induction regs with
  | nil => simp [sepRegionsToMem, readMemRegions16] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, dq, bs⟩
      simp only [sepRegionsToMem, List.map_cons, readMemRegions16] at hread
      by_cases hcond : decide ((addr - base).toNat + 16 ≤ bs.length) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hread
        have hbnd : (addr - base).toNat + 16 ≤ bs.length := of_decide_eq_true hcond
        subst hread
        have hlen : (AtomSep.Pure.readSlice bs (addr - base).toNat 16).length = 16 :=
          AtomSep.Pure.readSlice_length hbnd
        have hlen1 : ((AtomSep.Pure.readSlice bs (addr - base).toNat 16).take 8).length = 8 := by
          rw [List.length_take]; omega
        have hlen2 : ((AtomSep.Pure.readSlice bs (addr - base).toNat 16).drop 8).length = 8 := by
          rw [List.length_drop]; omega
        obtain ⟨Rsub, hfwd, hbwd⟩ :=
          W.ptsTo_focus (dq := dq) (addr_eq_base_add_sub_toNatW base addr) hbnd
        have hsplit :
            W.ptsTo addr dq (AtomSep.Pure.readSlice bs (addr - base).toNat 16) =
              W.sepConj (W.ptsTo addr dq ((AtomSep.Pure.readSlice bs (addr - base).toNat 16).take 8))
                (W.ptsTo (addr + 8#64) dq ((AtomSep.Pure.readSlice bs (addr - base).toNat 16).drop 8)) := by
          have happ := W.ptsTo_append (addr := addr) (dq := dq)
            (bs1 := (AtomSep.Pure.readSlice bs (addr - base).toNat 16).take 8)
            (bs2 := (AtomSep.Pure.readSlice bs (addr - base).toNat 16).drop 8)
            (by rw [hlen1, hlen2]; decide)
          rw [List.take_append_drop, hlen1] at happ
          exact happ
        refine ⟨dq, W.sepConj Rsub (regionsOwnW W rest), hlen1, hlen2, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          refine W.entails_trans (W.sepConj_mono_left _ hfwd) ?_
          rw [hsplit, W.sepConj_assoc, W.sepConj_assoc]
          exact W.entails_refl
        · dsimp only [regionsOwnW]
          refine W.entails_trans ?_ (W.sepConj_mono_left _ hbwd)
          rw [hsplit, W.sepConj_assoc, W.sepConj_assoc]
          exact W.entails_refl
      · have hcond' : decide ((addr - base).toNat + 16 ≤ bs.length) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hread
        rcases ih hread with ⟨dq', R', hlen1, hlen2, hfwd, hbwd⟩
        refine ⟨dq', W.sepConj (W.ptsTo base dq bs) R', hlen1, hlen2, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
          rw [W.sepConj_left_comm (W.ptsTo base dq bs), W.sepConj_left_comm (W.ptsTo base dq bs)]
          exact W.entails_refl
        · dsimp only [regionsOwnW]
          refine W.entails_trans ?_ (W.sepConj_mono_right _ hbwd)
          rw [W.sepConj_left_comm (W.ptsTo base dq bs), W.sepConj_left_comm (W.ptsTo base dq bs)]
          exact W.entails_refl

/-- Every successful 32-byte read from `readMemRegions32` focuses two adjacent 16-byte slices
    under a single fractional permission `dq` out of `regionsOwnW W` and restores unchanged. -/
theorem readMemRegions32_soundW {W : VDecWorld} {regs : List SepRegion} {addr : BitVec 64}
    {slice : List (BitVec 8)}
    (hread : readMemRegions32 (sepRegionsToMem regs) addr = some slice) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      (slice.take 16).length = 16 ∧
      (slice.drop 16).length = 16 ∧
      W.Entails (regionsOwnW W regs)
        (W.sepConj (W.ptsTo addr dq (slice.take 16))
          (W.sepConj (W.ptsTo (addr + 16#64) dq (slice.drop 16)) R)) ∧
      W.Entails
        (W.sepConj (W.ptsTo addr dq (slice.take 16))
          (W.sepConj (W.ptsTo (addr + 16#64) dq (slice.drop 16)) R))
        (regionsOwnW W regs) := by
  induction regs with
  | nil => simp [sepRegionsToMem, readMemRegions32] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, dq, bs⟩
      simp only [sepRegionsToMem, List.map_cons, readMemRegions32] at hread
      by_cases hcond : decide ((addr - base).toNat + 32 ≤ bs.length) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hread
        have hbnd : (addr - base).toNat + 32 ≤ bs.length := of_decide_eq_true hcond
        subst hread
        have hlen : (AtomSep.Pure.readSlice bs (addr - base).toNat 32).length = 32 :=
          AtomSep.Pure.readSlice_length hbnd
        have hlen1 : ((AtomSep.Pure.readSlice bs (addr - base).toNat 32).take 16).length = 16 := by
          rw [List.length_take]; omega
        have hlen2 : ((AtomSep.Pure.readSlice bs (addr - base).toNat 32).drop 16).length = 16 := by
          rw [List.length_drop]; omega
        obtain ⟨Rsub, hfwd, hbwd⟩ :=
          W.ptsTo_focus (dq := dq) (addr_eq_base_add_sub_toNatW base addr) hbnd
        have hsplit :
            W.ptsTo addr dq (AtomSep.Pure.readSlice bs (addr - base).toNat 32) =
              W.sepConj (W.ptsTo addr dq ((AtomSep.Pure.readSlice bs (addr - base).toNat 32).take 16))
                (W.ptsTo (addr + 16#64) dq ((AtomSep.Pure.readSlice bs (addr - base).toNat 32).drop 16)) := by
          have happ := W.ptsTo_append (addr := addr) (dq := dq)
            (bs1 := (AtomSep.Pure.readSlice bs (addr - base).toNat 32).take 16)
            (bs2 := (AtomSep.Pure.readSlice bs (addr - base).toNat 32).drop 16)
            (by rw [hlen1, hlen2]; decide)
          rw [List.take_append_drop, hlen1] at happ
          exact happ
        refine ⟨dq, W.sepConj Rsub (regionsOwnW W rest), hlen1, hlen2, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          refine W.entails_trans (W.sepConj_mono_left _ hfwd) ?_
          rw [hsplit, W.sepConj_assoc, W.sepConj_assoc]
          exact W.entails_refl
        · dsimp only [regionsOwnW]
          refine W.entails_trans ?_ (W.sepConj_mono_left _ hbwd)
          rw [hsplit, W.sepConj_assoc, W.sepConj_assoc]
          exact W.entails_refl
      · have hcond' : decide ((addr - base).toNat + 32 ≤ bs.length) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hread
        rcases ih hread with ⟨dq', R', hlen1, hlen2, hfwd, hbwd⟩
        refine ⟨dq', W.sepConj (W.ptsTo base dq bs) R', hlen1, hlen2, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          refine W.entails_trans (W.sepConj_mono_right _ hfwd) ?_
          rw [W.sepConj_left_comm (W.ptsTo base dq bs), W.sepConj_left_comm (W.ptsTo base dq bs)]
          exact W.entails_refl
        · dsimp only [regionsOwnW]
          refine W.entails_trans ?_ (W.sepConj_mono_right _ hbwd)
          rw [W.sepConj_left_comm (W.ptsTo base dq bs), W.sepConj_left_comm (W.ptsTo base dq bs)]
          exact W.entails_refl

/-- Every successful `len`-byte read from `readMemRegionsN` focuses a contiguous `len`-byte
    slice out of `regionsOwnW W` and restores unchanged. -/
theorem readMemRegionsN_soundW {W : VDecWorld} {regs : List SepRegion} {addr : BitVec 64}
    {len : Nat} {slice : List (BitVec 8)}
    (hread : readMemRegionsN (sepRegionsToMem regs) addr len = some slice) :
    ∃ (dq : Dfrac) (R : W.Prop_),
      slice.length = len ∧
      W.Entails (regionsOwnW W regs) (W.sepConj (W.ptsTo addr dq slice) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr dq slice) R) (regionsOwnW W regs) := by
  induction regs with
  | nil => simp [sepRegionsToMem, readMemRegionsN] at hread
  | cons hd rest ih =>
      rcases hd with ⟨base, dq, bs⟩
      simp only [sepRegionsToMem, List.map_cons, readMemRegionsN] at hread
      by_cases hcond : decide ((addr - base).toNat + len ≤ bs.length) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at hread
        have hbnd : (addr - base).toNat + len ≤ bs.length := of_decide_eq_true hcond
        subst hread
        have hlen : (AtomSep.Pure.readSlice bs (addr - base).toNat len).length = len :=
          AtomSep.Pure.readSlice_length hbnd
        obtain ⟨Rsub, hfwd, hbwd⟩ :=
          W.ptsTo_focus (dq := dq) (addr_eq_base_add_sub_toNatW base addr) hbnd
        refine ⟨dq, W.sepConj Rsub (regionsOwnW W rest), hlen, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.sepConj_mono_left _ hfwd)
            (W.entails_of_eq (W.sepConj_assoc _ _ _))
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
            (W.sepConj_mono_left _ hbwd)
      · have hcond' : decide ((addr - base).toNat + len ≤ bs.length) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hread
        rcases ih hread with ⟨dq', R', hlen, hfwd, hbwd⟩
        refine ⟨dq', W.sepConj (W.ptsTo base dq bs) R', hlen, ?_, ?_⟩
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.sepConj_mono_right _ hfwd)
            (W.entails_of_eq (W.sepConj_left_comm _ _ _))
        · dsimp only [regionsOwnW]
          exact W.entails_trans (W.entails_of_eq (W.sepConj_left_comm _ _ _))
            (W.sepConj_mono_right _ hbwd)

/-- Soundness of straight-line pure / read-only operation evaluation into `wpOpsW W`. -/
theorem evalPureOps_soundW [FpSemantics] {W : VDecWorld} {callees : CalleeEnvW W} {ab : AllocaId → BitVec 64}
    {regs : List SepRegion} {ops : List Op} {env env' : List Val}
    {R : W.Prop_} {k : List Val → W.Prop_ → Prop}
    (heval : evalPureOps callees.symAddr (sepRegionsToMem regs) ops env = some env')
    (hk : wpOpsW W callees ab [] env' (W.sepConj (regionsOwnW W regs) R) k) :
    wpOpsW W callees ab ops env (W.sepConj (regionsOwnW W regs) R) k := by
  induction ops generalizing env with
  | nil =>
      simp only [evalPureOps, Option.some.injEq] at heval
      subst heval
      exact hk
  | cons op rest ih =>
      cases op with
      | pure p args =>
          cases p with
          | allocaAddr _ _ | entrySp32 _ _ => simp [evalPureOps] at heval
          | _ =>
              simp only [evalPureOps] at heval
              apply wpOpsW_step
              dsimp only [wpOpStepW]
              rw [evalPureOp_allocaBase_irrel callees.symAddr ab (fun _ => 0#64) _ _
                (by intro _ _ h; cases h) (by intro _ _ h; cases h)]
              exact ih heval
      | load w signed out64 addrIdx =>
          simp only [evalPureOps, bind, Option.bind] at heval
          cases hread : readMemRegions (sepRegionsToMem regs) (envGet env addrIdx).as64 w with
          | none => simp [hread] at heval
          | some bs =>
              simp only [hread] at heval
              rcases readMemRegions_soundW (W := W) hread with ⟨dq, Rreg, hlen, hfwd, hbwd⟩
              apply wpOpsW_step
              refine ⟨dq, bs, W.sepConj Rreg R, hlen, ?_, ?_⟩
              · exact W.entails_trans (W.sepConj_mono_left R hfwd)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _))
              · refine wpOpsW.conseq ?_ (ih heval)
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.sepConj_mono_left R hbwd)
      | loadPair64 addrIdx =>
          simp only [evalPureOps, bind, Option.bind] at heval
          cases hread : readMemRegions16 (sepRegionsToMem regs) (envGet env addrIdx).as64 with
          | none => simp [hread] at heval
          | some bs =>
              simp only [hread] at heval
              rcases readMemRegions16_soundW (W := W) hread with ⟨dq, Rreg, hlen1, hlen2, hfwd, hbwd⟩
              apply wpOpsW_step
              refine ⟨dq, bs.take 8, bs.drop 8, W.sepConj Rreg R, hlen1, hlen2, ?_, ?_⟩
              · exact W.entails_trans (W.sepConj_mono_left R hfwd)
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
              · refine wpOpsW.conseq ?_ (ih heval)
                exact W.entails_trans
                  (W.entails_of_eq (by rw [W.sepConj_assoc, W.sepConj_assoc]))
                  (W.sepConj_mono_left R hbwd)
      | loadD addrIdx =>
          simp only [evalPureOps, bind, Option.bind] at heval
          cases hread : readMemRegions (sepRegionsToMem regs) (envGet env addrIdx).as64 .X64 with
          | none => simp [hread] at heval
          | some bs =>
              simp only [hread] at heval
              rcases readMemRegions_soundW (W := W) hread with ⟨dq, Rreg, hlen, hfwd, hbwd⟩
              apply wpOpsW_step
              refine ⟨dq, bs, W.sepConj Rreg R, hlen, ?_, ?_⟩
              · exact W.entails_trans (W.sepConj_mono_left R hfwd)
                  (W.entails_of_eq (W.sepConj_assoc _ _ _))
              · refine wpOpsW.conseq ?_ (ih heval)
                exact W.entails_trans (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
                  (W.sepConj_mono_left R hbwd)
      | undef64 | loadQ _ | loadPairQ _ | loadVecN _ _ _
      | store _ _ _ | storePair64 _ _ _ | storeD _ _ | storeQ _ _ | storePairQ _ _ _
      | storeVecN _ _ _ | loadAtomic _ _ _ | storeAtomic _ _ _ | atomicRmw _ _ _ _ _
      | cas _ _ _ _ _ | stxr _ _ _ | call _ _ _ _ | callIndirect _ _ _ _ _ _ =>
          simp [evalPureOps] at heval

/-- Reduce a `wpSwitchW` obligation to the unique matching `lookupSwitch` arm. -/
theorem wpSwitchW_of_lookupSwitch {W : VDecWorld}
    {onJump : BlockId → List Val → W.Prop_ → Prop}
    {env : List Val} {v : BitVec 64} {P : W.Prop_}
    {cases : List (BitVec 64 × BlockId × List Nat)}
    {tgt : BlockId} {jargs : List Nat}
    (hlu : lookupSwitch v cases = some (tgt, jargs))
    (hjump : onJump tgt (envGetList env jargs) P) :
    wpSwitchW W onJump env v P cases := by
  induction cases with
  | nil => simp [lookupSwitch] at hlu
  | cons hd rest ih =>
      rcases hd with ⟨k, t, args⟩
      constructor
      · intro hvk
        have hEq : some (t, args) = some (tgt, jargs) := by
          simpa [lookupSwitch, hvk] using hlu
        cases hEq
        exact hjump
      · intro hne
        have hbeq : (v == k) = false := beq_false_of_ne hne
        have hrest : lookupSwitch v rest = some (tgt, jargs) := by
          simpa [lookupSwitch, hbeq] using hlu
        exact ih hrest

/-- Once-and-for-all soundness of `evalPureFuel` into `IRReachesW W`. -/
theorem evalPureFuel_soundW [FpSemantics] {W : VDecWorld} {fn : IRFn} {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {regs : List SepRegion} {post : List Val → W.Prop_}
    {fuel : Nat} {bid : BlockId} {args retVals : List Val} {R : W.Prop_}
    (heval : evalPureFuel fn callees.symAddr (sepRegionsToMem regs) fuel bid args = some retVals)
    (hpost : W.Entails (W.sepConj (regionsOwnW W regs) R) (post retVals)) :
    IRReachesW W fn callees ab post bid args (W.sepConj (regionsOwnW W regs) R) := by
  induction fuel generalizing bid args with
  | zero => simp [evalPureFuel] at heval
  | succ fuel ih =>
      simp only [evalPureFuel, bind, Option.bind] at heval
      cases hblk : fn.blocks[bid]? with
      | none => simp [hblk] at heval
      | some blk =>
          simp only [hblk] at heval
          cases hops : evalPureOps callees.symAddr (sepRegionsToMem regs) blk.ops args.reverse with
          | none => simp [hops] at heval
          | some env =>
              simp only [hops] at heval
              apply IRReachesW.step hblk
              dsimp only [wpBlockW]
              apply evalPureOps_soundW hops
              apply wpOpsW.nil
              cases hterm : blk.term with
              | ret vs =>
                  simp only [hterm, Option.some.injEq] at heval
                  dsimp only [wpTermW]
                  rw [heval]
                  exact W.entails_trans hpost (W.bupd_intro _)
              | jump tgt jargs =>
                  simp only [hterm] at heval
                  dsimp only [wpTermW]
                  exact ih heval
              | condBr c tTgt tArgs fTgt fArgs =>
                  simp only [hterm] at heval
                  dsimp only [wpTermW]
                  constructor
                  · intro ht
                    simp only [ht, ↓reduceIte] at heval
                    exact ih heval
                  · intro hf
                    simp only [hf, Bool.false_eq_true, ↓reduceIte] at heval
                    exact ih heval
              | switch scrut cases =>
                  simp only [hterm] at heval
                  cases hsw : lookupSwitch (envGet env scrut).as64 cases with
                  | none => simp [hsw] at heval
                  | some arm =>
                      rcases arm with ⟨tgt, jargs⟩
                      simp only [hsw] at heval
                      dsimp only [wpTermW]
                      exact wpSwitchW_of_lookupSwitch hsw (ih heval)
              | tailCall _ _ | callNoRet _ _ | tailCallIndirect _ _ _ _ | unreachable =>
                  simp [hterm] at heval

/-- Soundness corollary for acyclic functions certified by `extractPure` over any `W : VDecWorld`. -/
theorem extractPure_soundW [FpSemantics] {W : VDecWorld} {fn : IRFn} {p : PureProg} {callees : CalleeEnvW W}
    {ab : AllocaId → BitVec 64} {regs : List SepRegion} {post : List Val → W.Prop_}
    {args retVals : List Val} {R : W.Prop_}
    (hextract : extractPure fn = some p)
    (heval : evalPure p callees.symAddr (sepRegionsToMem regs) args = some retVals)
    (hpost : W.Entails (W.sepConj (regionsOwnW W regs) R) (post retVals)) :
    IRReachesW W fn callees ab post fn.entry args (W.sepConj (regionsOwnW W regs) R) := by
  have hfn : p.fn = fn := extractPure_fn hextract
  unfold evalPure at heval
  rw [hfn] at heval
  exact evalPureFuel_soundW heval hpost

end VDec.Extract
