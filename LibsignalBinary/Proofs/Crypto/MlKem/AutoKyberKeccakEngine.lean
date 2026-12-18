/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine -- proof-setup: allow-public-import
public meta import Lean
public meta import ProofLib
public meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 -- proof-setup: allow-public-import

/-!
# Generic 24-Round Kyber-1024 Inline `Keccak-f[1600]` Loop Driver & Tactic (`AutoKyberKeccakEngine`)

Unifies the 24-round backward-induction loop, branch-back/exit handling, `KeccakKeep`
plumbing, and one-line `prove_kyber_keccak24` tactic across all 24 inline Kyber-1024 Keccak loops
(`KyberSampleKeccakEnc`, `KyberSampleKeccakDec`, `KyberKeyGenSampleKeccak1..3`) (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Reaches regsOwn subPState)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Spec.Keccak (
  KeccakState keccakRoundConstants keccakF1600Round keccakF1600
)
open LibsignalBinary.Proofs.Crypto.MlKem.KeccakNeonDefs (keccakRcAtom dualLane)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a (
  keccakRoundsFrom keccakRoundsFrom_zero keccakRoundsFrom_23 keccakRoundsFrom_step
  bne_8r_ne_0xc0
)
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (
  step_seg_keccakRc_ld1r bv64_ofNat_8r_add8
  bind_regs_code3 finish_round_regs reaches_uninit16_at reaches_rw_sp_lane
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoKeccakEngine (
  KeccakKeepX8X9 KeccakKeepX8X9_refl KeccakKeepX8X9_trans
  KeccakKeepX10X11 KeccakKeepX10X11_refl KeccakKeepX10X11_trans
)

attribute [local irreducible] keccakF1600 keccakF1600Round

private theorem step_kyber_keccak_from
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sub : CodeAtom) (bodyEnd loopLen : Nat)
    (mem exitMem : KeccakState → KeccakState → SepProp)
    (vState : MachineRegs → KeccakState → KeccakState → Prop)
    (keep : MachineRegs → MachineRegs → Prop)
    (staticInv : MachineRegs → Prop)
    (getCnt : MachineRegs → BitVec 64)
    (hKeepTrans : ∀ {a b c}, keep a b → keep b c → keep a c)
    (hStaticKeep : ∀ {a b}, keep a b → staticInv a → staticInv b)
    (hRound : ∀ (r : Nat), r < 24 → ∀ (s0 s1 : KeccakState) {rb : MachineRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      staticInv rb → getCnt rb = BitVec.ofNat 64 (8 * r) → vState rb s0 s1 →
      (∀ rb' : MachineRegs, keep rb rb' →
        let rc := keccakRoundConstants.getD r 0#64
        let s0' := keccakF1600Round s0 rc
        let s1' := keccakF1600Round s1 rc
        getCnt rb' = BitVec.ofNat 64 (8 * (r + 1)) →
        rb'.pstate = subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
        vState rb' s0' s1' →
        Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
          (CodeAtomLoaded sub pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
            exitMem s0' s1' ∗ R) post) →
      Reaches onExit (pl.atomAddr sub.id)
        (CodeAtomLoaded sub pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
          mem s0 s1 ∗ R) post)
    (hBrBack : ∀ (r : Nat), r < 23 → ∀ (s0' s1' : KeccakState) {rb1 : MachineRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      getCnt rb1 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb1.pstate = subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      vState rb1 s0' s1' →
      (∀ rb2 : MachineRegs, keep rb1 rb2 →
        getCnt rb2 = BitVec.ofNat 64 (8 * (r + 1)) → vState rb2 s0' s1' →
        Reaches onExit (pl.atomAddr sub.id)
          (CodeAtomLoaded sub pl ∗ regsOwn rb2 ∗ RODataAtomLoaded keccakRcAtom pl ∗
            mem s0' s1' ∗ R) post) →
      Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
        (CodeAtomLoaded sub pl ∗ regsOwn rb1 ∗ RODataAtomLoaded keccakRcAtom pl ∗
          exitMem s0' s1' ∗ R) post)
    (hBrExit : ∀ (s0' s1' : KeccakState) {rb1 : MachineRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      getCnt rb1 = 0xc0#64 →
      rb1.pstate = subPState 0xc0#64 0xc0#64 →
      vState rb1 s0' s1' →
      (∀ rb2 : MachineRegs, keep rb1 rb2 →
        getCnt rb2 = 0xc0#64 → vState rb2 s0' s1' →
        Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 loopLen)
          (CodeAtomLoaded sub pl ∗ regsOwn rb2 ∗ RODataAtomLoaded keccakRcAtom pl ∗
            exitMem s0' s1' ∗ R) post) →
      Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
        (CodeAtomLoaded sub pl ∗ regsOwn rb1 ∗ RODataAtomLoaded keccakRcAtom pl ∗
          exitMem s0' s1' ∗ R) post) :
    ∀ (rem : Nat), rem ≤ 23 →
      ∀ (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp},
        staticInv rb → getCnt rb = BitVec.ofNat 64 (8 * (23 - rem)) → vState rb s0 s1 →
        (∀ rb' : MachineRegs, keep rb rb' →
          let s0F := keccakRoundsFrom (23 - rem) s0
          let s1F := keccakRoundsFrom (23 - rem) s1
          getCnt rb' = 0xc0#64 → vState rb' s0F s1F →
          Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 loopLen)
            (CodeAtomLoaded sub pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
              exitMem s0F s1F ∗ R) post) →
        Reaches onExit (pl.atomAddr sub.id)
          (CodeAtomLoaded sub pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
            mem s0 s1 ∗ R) post := by
  intro rem; induction rem with
  | zero =>
    intro _ s0 s1 rb R post hst hcnt hv hcont
    have hr23 : (23 - 0 : Nat) = 23 := rfl
    rw [hr23] at hcnt hcont; dsimp only at hcont
    rw [keccakRoundsFrom_23, keccakRoundsFrom_23] at hcont
    exact hRound 23 (by omega) s0 s1 hst hcnt hv fun rb1 hk1 hcnt1 hpst1 hv1 =>
      hBrExit _ _ hcnt1 hpst1 hv1 fun rb2 hk2 hcnt2 hv2 =>
        hcont rb2 (hKeepTrans hk1 hk2) hcnt2 hv2
  | succ rem' ih =>
    intro hrem s0 s1 rb R post hst hcnt hv hcont
    let r := 23 - (rem' + 1)
    have hr_lt : r < 23 := by omega
    have hr_succ : 23 - rem' = r + 1 := by omega
    dsimp only at hcont
    rw [show 23 - (rem' + 1) = r from rfl,
      keccakRoundsFrom_step hr_lt, keccakRoundsFrom_step hr_lt] at hcont
    exact hRound r (by omega) s0 s1 hst hcnt hv fun rb1 hk1 hcnt1 hpst1 hv1 =>
      hBrBack r hr_lt _ _ hcnt1 hpst1 hv1 fun rb2 hk2 hcnt2 hv2 => by
        have hk12 := hKeepTrans hk1 hk2
        have hstep := ih (by omega)
          (keccakF1600Round s0 (keccakRoundConstants.getD r 0#64))
          (keccakF1600Round s1 (keccakRoundConstants.getD r 0#64))
          (rb := rb2) (R := R) (post := post)
          (hStaticKeep hk12 hst) (by rw [hr_succ]; exact hcnt2) hv2
          (fun rb' hk' hcnt' hv' => by
            rw [hr_succ] at hv' ⊢
            exact hcont rb' (hKeepTrans hk12 hk') hcnt' hv')
        exact hstep

/-- Complete 24-round Kyber-1024 inline Keccak loop driver. -/
theorem step_kyber_keccak24_loop
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sub : CodeAtom) (bodyEnd loopLen : Nat)
    (mem exitMem : KeccakState → KeccakState → SepProp)
    (vState : MachineRegs → KeccakState → KeccakState → Prop)
    (keep : MachineRegs → MachineRegs → Prop)
    (staticInv : MachineRegs → Prop)
    (getCnt : MachineRegs → BitVec 64)
    (hKeepTrans : ∀ {a b c}, keep a b → keep b c → keep a c)
    (hStaticKeep : ∀ {a b}, keep a b → staticInv a → staticInv b)
    (hRound : ∀ (r : Nat), r < 24 → ∀ (s0 s1 : KeccakState) {rb : MachineRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      staticInv rb → getCnt rb = BitVec.ofNat 64 (8 * r) → vState rb s0 s1 →
      (∀ rb' : MachineRegs, keep rb rb' →
        let rc := keccakRoundConstants.getD r 0#64
        let s0' := keccakF1600Round s0 rc
        let s1' := keccakF1600Round s1 rc
        getCnt rb' = BitVec.ofNat 64 (8 * (r + 1)) →
        rb'.pstate = subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
        vState rb' s0' s1' →
        Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
          (CodeAtomLoaded sub pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
            exitMem s0' s1' ∗ R) post) →
      Reaches onExit (pl.atomAddr sub.id)
        (CodeAtomLoaded sub pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
          mem s0 s1 ∗ R) post)
    (hBrBack : ∀ (r : Nat), r < 23 → ∀ (s0' s1' : KeccakState) {rb1 : MachineRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      getCnt rb1 = BitVec.ofNat 64 (8 * (r + 1)) →
      rb1.pstate = subPState (BitVec.ofNat 64 (8 * (r + 1))) 0xc0#64 →
      vState rb1 s0' s1' →
      (∀ rb2 : MachineRegs, keep rb1 rb2 →
        getCnt rb2 = BitVec.ofNat 64 (8 * (r + 1)) → vState rb2 s0' s1' →
        Reaches onExit (pl.atomAddr sub.id)
          (CodeAtomLoaded sub pl ∗ regsOwn rb2 ∗ RODataAtomLoaded keccakRcAtom pl ∗
            mem s0' s1' ∗ R) post) →
      Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
        (CodeAtomLoaded sub pl ∗ regsOwn rb1 ∗ RODataAtomLoaded keccakRcAtom pl ∗
          exitMem s0' s1' ∗ R) post)
    (hBrExit : ∀ (s0' s1' : KeccakState) {rb1 : MachineRegs}
      {R : SepProp} {post : BitVec 64 → SepProp},
      getCnt rb1 = 0xc0#64 →
      rb1.pstate = subPState 0xc0#64 0xc0#64 →
      vState rb1 s0' s1' →
      (∀ rb2 : MachineRegs, keep rb1 rb2 →
        getCnt rb2 = 0xc0#64 → vState rb2 s0' s1' →
        Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 loopLen)
          (CodeAtomLoaded sub pl ∗ regsOwn rb2 ∗ RODataAtomLoaded keccakRcAtom pl ∗
            exitMem s0' s1' ∗ R) post) →
      Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 bodyEnd)
        (CodeAtomLoaded sub pl ∗ regsOwn rb1 ∗ RODataAtomLoaded keccakRcAtom pl ∗
          exitMem s0' s1' ∗ R) post)
    (s0 s1 : KeccakState) {rb : MachineRegs} {R : SepProp} {post : BitVec 64 → SepProp}
    (hst : staticInv rb) (hcnt : getCnt rb = 0#64) (hv : vState rb s0 s1)
    (hcont : ∀ rb' : MachineRegs, keep rb rb' →
      getCnt rb' = 0xc0#64 → vState rb' (keccakF1600 s0) (keccakF1600 s1) →
      Reaches onExit (pl.atomAddr sub.id + BitVec.ofNat 64 loopLen)
        (CodeAtomLoaded sub pl ∗ regsOwn rb' ∗ RODataAtomLoaded keccakRcAtom pl ∗
          exitMem (keccakF1600 s0) (keccakF1600 s1) ∗ R) post) :
    Reaches onExit (pl.atomAddr sub.id)
      (CodeAtomLoaded sub pl ∗ regsOwn rb ∗ RODataAtomLoaded keccakRcAtom pl ∗
        mem s0 s1 ∗ R) post :=
  step_kyber_keccak_from sub bodyEnd loopLen mem exitMem vState keep staticInv getCnt
    hKeepTrans hStaticKeep hRound hBrBack hBrExit 23 (by omega) s0 s1 hst hcnt hv
    (fun rb' hk' hcnt' hv' => by
      rw [show (23 - 23 : Nat) = 0 from rfl, keccakRoundsFrom_zero, keccakRoundsFrom_zero] at hv' ⊢
      exact hcont rb' hk' hcnt' hv')

/-- Helper for rewriting `rb` to `{ rb with x8 := cnt, pstate := pst }` at a branch site. -/
theorem rb_eq_with_x8_pst {rb : MachineRegs} {cnt : BitVec 64} {pst : Arm64.PState}
    (h1 : rb.x8 = cnt) (h2 : rb.pstate = pst) :
    rb = { rb with x8 := cnt, pstate := pst } := by
  cases rb; dsimp only at *; subst h1 h2; rfl

/-- Helper for rewriting `rb` to `{ rb with x10 := cnt, pstate := pst }` at a branch site. -/
theorem rb_eq_with_x10_pst {rb : MachineRegs} {cnt : BitVec 64} {pst : Arm64.PState}
    (h1 : rb.x10 = cnt) (h2 : rb.pstate = pst) :
    rb = { rb with x10 := cnt, pstate := pst } := by
  cases rb; dsimp only at *; subst h1 h2; rfl

theorem keccakKeepX8X9_sp_x19 {sp rc : BitVec 64} {a b : MachineRegs}
    (hk : KeccakKeepX8X9 a b) (hs : a.sp = sp ∧ a.x19 = rc) : b.sp = sp ∧ b.x19 = rc := by
  mlkem_regs_trans hs hk

theorem keccakKeepX8X9_sp_x20 {sp rc : BitVec 64} {a b : MachineRegs}
    (hk : KeccakKeepX8X9 a b) (hs : a.sp = sp ∧ a.x20 = rc) : b.sp = sp ∧ b.x20 = rc := by
  mlkem_regs_trans hs hk

theorem keccakKeepX8X9_sp_x21 {sp rc : BitVec 64} {a b : MachineRegs}
    (hk : KeccakKeepX8X9 a b) (hs : a.sp = sp ∧ a.x21 = rc) : b.sp = sp ∧ b.x21 = rc := by
  mlkem_regs_trans hs hk

theorem keccakKeepX10X11_sp_x19 {sp rc : BitVec 64} {a b : MachineRegs}
    (hk : KeccakKeepX10X11 a b) (hs : a.sp = sp ∧ a.x19 = rc) : b.sp = sp ∧ b.x19 = rc := by
  mlkem_regs_trans hs hk

theorem keccakKeepX10X11_sp_x20 {sp rc : BitVec 64} {a b : MachineRegs}
    (hk : KeccakKeepX10X11 a b) (hs : a.sp = sp ∧ a.x20 = rc) : b.sp = sp ∧ b.x20 = rc := by
  mlkem_regs_trans hs hk

theorem keccakKeepX10X11_sp_x21 {sp rc : BitVec 64} {a b : MachineRegs}
    (hk : KeccakKeepX10X11 a b) (hs : a.sp = sp ∧ a.x21 = rc) : b.sp = sp ∧ b.x21 = rc := by
  mlkem_regs_trans hs hk

/-! ### Fast `O(1)` `Arm64.decode` Header-Bypass Lemmas for Keccak SIMD/Memory Instructions -/

private theorem k_ite_true {α : Sort _} {c : Prop} [inst : Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

private theorem k_ite_false {α : Sort _} {c : Prop} [inst : Decidable c] (hc : ¬c) (t e : α) :
    (if c then t else e) = e := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private theorem k_and_submask {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hsub : M &&& M' = M') (hval : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M'
      = u &&& (M &&& M') := by rw [hsub]
    _ = (u &&& M) &&& M' := (BitVec.and_assoc u M M').symm
    _ = V &&& M' := by rw [hu]
    _ = V' := hval

private theorem k_guard_false {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false) :
    ¬(((u &&& M') == V') = true) := by
  intro heq
  have h1 : u &&& M' = V' := eq_of_beq heq
  have h2 : V &&& M' = V' &&& M := by
    calc V &&& M'
        = (u &&& M) &&& M' := by rw [hu]
      _ = u &&& (M &&& M') := BitVec.and_assoc u M M'
      _ = u &&& (M' &&& M) := by rw [BitVec.and_comm M M']
      _ = (u &&& M') &&& M := (BitVec.and_assoc u M' M).symm
      _ = V' &&& M := by rw [h1]
  rw [h2, beq_self_eq_true] at hdisj
  cases hdisj

private theorem k_guard_eq_false {u M V C : BitVec 32}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false) :
    ¬((u == C) = true) := by
  intro heq
  have h1 : u = C := eq_of_beq heq
  rw [← h1, hu, beq_self_eq_true] at hdisj
  cases hdisj

private theorem k_guard_and_false {u M V M' V' : BitVec 32} {b : Bool}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false) :
    ¬((((u &&& M') == V') && b) = true) := by
  intro heq
  rw [Bool.and_eq_true] at heq
  exact k_guard_false hu hdisj heq.1

private theorem k_guard_or_false {u M V M1 V1 M2 V2 : BitVec 32}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false) :
    ¬((((u &&& M1) == V1) || ((u &&& M2) == V2)) = true) := by
  intro heq
  rw [Bool.or_eq_true] at heq
  cases heq with
  | inl h1 => exact k_guard_false hu hd1 h1
  | inr h2 => exact k_guard_false hu hd2 h2

private theorem k_ite_guard_false {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = e :=
  k_ite_false (k_guard_false hu hdisj) t e

private theorem k_ite_guard_eq_false {α : Sort _} {u M V C : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false := by rfl) :
    (if (u == C) = true then t else e) = e :=
  k_ite_false (k_guard_eq_false hu hdisj) t e

private theorem k_ite_guard_and_false {α : Sort _} {u M V M' V' : BitVec 32} {b : Bool} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if (((u &&& M') == V') && b) = true then t else e) = e :=
  k_ite_false (k_guard_and_false hu hdisj) t e

private theorem k_ite_guard_or_false {α : Sort _} {u M V M1 V1 M2 V2 : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false := by rfl)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false := by rfl) :
    (if (((u &&& M1) == V1) || ((u &&& M2) == V2)) = true then t else e) = e :=
  k_ite_false (k_guard_or_false hu hd1 hd2) t e

private theorem k_ite_guard_true {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hsub : (M &&& M' == M') = true := by rfl)
    (hval : (V &&& M' == V') = true := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = t :=
  k_ite_true (by rw [k_and_submask hu (eq_of_beq hsub) (eq_of_beq hval), beq_self_eq_true]) t e

local macro "k_step_decode_false " hu:ident : tactic =>
  `(tactic|
    first
    | rw [k_ite_guard_false $hu]
    | rw [k_ite_guard_eq_false $hu]
    | rw [k_ite_guard_and_false $hu]
    | rw [k_ite_guard_or_false $hu])

private theorem keccak_decode_of_simdLdstUnsigned {u : BitVec 32}
    (hu : u &&& 0x3f000000#32 = 0x3d000000#32) :
    Arm64.decode u =
      match Arm64.decodeSimdLoadStoreType (u.extractLsb' 30 2).toNat (u.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let offset : BitVec 64 := ((u.extractLsb' 10 12).zeroExtend 64) <<< scale
        let addr := Arm64.AddrMode.Offset (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) offset
        if isLoad then some (.ldrSimd sz (u.extractLsb' 0 5) addr)
        else some (.strSimd sz (u.extractLsb' 0 5) addr)
      | none => none := by
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat k_step_decode_false hu
  rw [k_ite_guard_true hu]
  rfl

theorem keccak_decode_simdLdstUnsigned_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x3d000000#32)
    (hf : (match Arm64.decodeSimdLoadStoreType (u.extractLsb' 30 2).toNat (u.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let offset : BitVec 64 := ((u.extractLsb' 10 12).zeroExtend 64) <<< scale
        let addr := Arm64.AddrMode.Offset (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) offset
        if isLoad then some (.ldrSimd sz (u.extractLsb' 0 5) addr)
        else some (.strSimd sz (u.extractLsb' 0 5) addr)
      | none => none) = some inst) :
    Arm64.decode u = some inst :=
  (keccak_decode_of_simdLdstUnsigned hu).trans hf

private theorem keccak_decode_of_simdImmShift {u : BitVec 32}
    (hu : u &&& 0x9f800400#32 = 0x0f000400#32) :
    Arm64.decode u =
      some (.simdImmShift (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 19 4) (u.extractLsb' 16 3) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) := by
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat k_step_decode_false hu
  rw [k_ite_guard_true hu]

theorem keccak_decode_simdImmShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f800400#32 = 0x0f000400#32)
    (hf : some (.simdImmShift (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 19 4) (u.extractLsb' 16 3) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst :=
  (keccak_decode_of_simdImmShift hu).trans hf

private theorem keccak_decode_of_simdThreeSame {u : BitVec 32}
    (hu : u &&& 0x9f200400#32 = 0x0e200400#32) :
    Arm64.decode u =
      some (.simdThreeSame (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) := by
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat k_step_decode_false hu
  rw [k_ite_guard_true hu]

theorem keccak_decode_simdThreeSame_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f200400#32 = 0x0e200400#32)
    (hf : some (.simdThreeSame (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst :=
  (keccak_decode_of_simdThreeSame hu).trans hf

section MetaTactics
open Lean Meta Elab Tactic
open LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0 (evalGroundNatLit? evalGroundBvAny?)

private meta partial def collectSepList (e : Expr) (acc : Array Expr) : Array Expr :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``AtomSep.sepConj 2 then
    let acc1 := collectSepList (c.getArg! 0) acc
    collectSepList (c.getArg! 1) acc1
  else
    acc.push c

private meta partial def collectAndList (e : Expr) (acc : Array Expr) : Array Expr :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``And 2 then
    let acc1 := collectAndList (c.getArg! 0) acc
    collectAndList (c.getArg! 1) acc1
  else
    acc.push c

private meta def extractSpOff? (addr : Expr) : Option Nat :=
  let c := addr.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 then
    match evalGroundBvAny? (c.getArg! 5) with
    | some (_, v) => some v
    | none => none
  else
    none

private meta def hwRoundLaneIdent (k : Nat) : Ident :=
  mkCIdent (`LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0a ++ Name.mkSimple s!"hwRoundLane_{k}")

/-- Build an `O(log K)` `word32OfBytesLE atom.bytes off = w` proof from a certified `CodeWordTree`. -/
private meta def mkWord32FromTreeProof (atomExpr treeConst treeOkConst : Expr)
    (nWords : Nat) (offExpr wExpr : Expr) : MetaM Expr := do
  let bv32Ty := mkApp (mkConst ``BitVec) (mkNatLit 32)
  let optBv32 := mkApp (mkConst ``Option [Level.zero]) bv32Ty
  let modExpr ← mkAppM ``HMod.hMod #[offExpr, mkNatLit 4]
  let hAlign ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) (mkNatLit 0))
    (← mkEq modExpr (mkNatLit 0))
  let divExpr ← mkAppM ``HDiv.hDiv #[offExpr, mkNatLit 4]
  let lkpExpr := mkApp2 (mkConst ``AtomSep.ObjLink.CodeWordTree.lookupRaw) treeConst divExpr
  let someW := mkApp2 (mkConst ``Option.some [Level.zero]) bv32Ty wExpr
  let hLookup ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) optBv32 someW)
    (← mkEq lkpExpr someW)
  return mkAppN (mkConst ``AtomSep.ObjLink.CodeWordTree.word32OfBytesLE_of_lookupRaw)
    #[atomExpr, treeConst, mkNatLit nWords, offExpr, wExpr, treeOkConst, hAlign, hLookup]

/-- DAG-preserving rewrite replacing every `@id (word32OfBytesLE atom.bytes off = w) _` leaf
    with an `O(log K)` `CodeWordTree.word32OfBytesLE_of_lookupRaw` proof and every
    `@id (Arm64.decode w = some inst) _` SIMD/ldst leaf with an `O(1)` header-bypass proof. -/
private meta partial def rewriteWord32WithTree (atomNm : Name) (atomExpr treeConst treeOkConst : Expr)
    (nWords : Nat) (e : Expr) : MonadCacheT ExprStructEq Expr MetaM Expr :=
  checkCache (⟨e⟩ : ExprStructEq) fun _ => do
    if e.isAppOfArity ``id 2 then
      let ty := (e.getArg! 0).cleanupAnnotations
      if let some (_, lhs, rhs) := ty.eq? then
        let lhsC := lhs.cleanupAnnotations
        if lhsC.isAppOfArity ``Arm64.word32OfBytesLE 2 then
          let bsArg := (lhsC.getArg! 0).cleanupAnnotations
          let offExpr := lhsC.getArg! 1
          if bsArg.isAppOfArity ``AtomSep.ObjLink.CodeAtom.bytes 1 &&
             (bsArg.getArg! 0).cleanupAnnotations.isConstOf atomNm then
            if let some offVal := evalGroundNatLit? offExpr then
              if offVal % 4 == 0 && offVal / 4 < nWords then
                return ← mkWord32FromTreeProof atomExpr treeConst treeOkConst nWords offExpr rhs
        else if lhsC.isAppOfArity ``Arm64.decode 1 then
          let wArg := lhsC.getArg! 0
          if let some (32, wNat) := evalGroundBvAny? wArg then
            let rhsC := rhs.cleanupAnnotations
            if rhsC.isAppOfArity ``Option.some 2 then
              let instExpr := rhsC.getArg! 1
              let wU32 := wNat.toUInt32
              let mkBv32 (v : UInt32) : Expr :=
                mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit v.toNat)
              if (wU32 &&& 0x3f000000) == 0x3d000000 then
                return mkAppN (mkConst ``keccak_decode_simdLdstUnsigned_eq)
                  #[wArg, instExpr, ← mkEqRefl (mkBv32 0x3d000000), ← mkEqRefl rhs]
              else if (wU32 &&& 0x9f800400) == 0x0f000400 then
                return mkAppN (mkConst ``keccak_decode_simdImmShift_eq)
                  #[wArg, instExpr, ← mkEqRefl (mkBv32 0x0f000400), ← mkEqRefl rhs]
              else if (wU32 &&& 0x9f200400) == 0x0e200400 then
                return mkAppN (mkConst ``keccak_decode_simdThreeSame_eq)
                  #[wArg, instExpr, ← mkEqRefl (mkBv32 0x0e200400), ← mkEqRefl rhs]
    match e with
    | .app f a =>
      let f' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords f
      let a' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords a
      return e.updateApp! f' a'
    | .lam _ t b _ =>
      let b' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords b
      return e.updateLambdaE! t b'
    | .letE _ t v b _ =>
      let v' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords v
      let b' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords b
      return e.updateLetE! t v' b'
    | .mdata _ b =>
      let b' ← rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords b
      return e.updateMData! b'
    | _ => return e

/-- Rewrite `Arm64.decode (word32OfBytesLE atom.bytes off) = some instr` using a `CodeWordTree`
    word proof so `Arm64.decode` evaluates only on a 32-bit literal instead of scanning `atom.bytes`. -/
private meta def mkDecodeFromTreeProof (atomExpr treeConst treeOkConst : Expr)
    (nWords off : Nat) (wBv : BitVec 32) (expectedRhs : Expr) : MetaM Expr := do
  let offExpr := mkNatLit off
  let wExpr := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 32) (mkNatLit wBv.toNat)
  let hWord ← mkWord32FromTreeProof atomExpr treeConst treeOkConst nWords offExpr wExpr
  let decW := mkApp (mkConst ``Arm64.decode) wExpr
  let optInstr := mkApp (mkConst ``Option [Level.zero]) (mkConst ``Arm64.Instr)
  let hDec ← mkExpectedTypeHint
    (mkApp2 (mkConst ``Eq.refl [Level.one]) optInstr expectedRhs)
    (← mkEq decW expectedRhs)
  let hCongr ← mkCongrArg (mkConst ``Arm64.decode) hWord
  mkEqTrans hCongr hDec

/-- One-line tactic proving any Kyber-1024 24-round inline `Keccak-f[1600]` loop theorem
    (`encK0..7`, `decK0..7`, `kgK0..7`) directly from its atom, `Mem`/`ExitMem`/`VState` defs,
    and instruction offsets. -/
elab "prove_kyber_keccak24"
    ppSpace atomId:ident ppSpace lenId:ident ppSpace norelId:ident ppSpace alignId:ident
    ppSpace memId:ident ppSpace exitMemId:ident ppSpace vStateId:ident
    ppSpace hsp16Id:ident ppSpace ld1rOff:num ppSpace bodyEnd:num ppSpace loopLen:num
    ppSpace rnBits:num ppSpace rm:num ppSpace vt:num : tactic => withMainContext do
  let lctx ← getLCtx
  let memNm ← resolveGlobalConstNoOverload memId
  let exitMemNm ← resolveGlobalConstNoOverload exitMemId
  let vStateNm ← resolveGlobalConstNoOverload vStateId
  -- Locate standard hypotheses in local context
  let mut hspId? : Option Ident := none
  let mut hrcId? : Option Ident := none
  let mut rcRegStr : String := ""
  let mut hcntId? : Option Ident := none
  let mut cntRegStr : String := ""
  let mut hvDecl? : Option LocalDecl := none
  let mut hcontId? : Option Ident := none
  let mut spExpr? : Option Expr := none
  let mut plExpr? : Option Expr := none
  let mut s0Expr? : Option Expr := none
  let mut s1Expr? : Option Expr := none
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty := (← instantiateMVars decl.type).cleanupAnnotations
    if let some (_, lhs, rhs) := ty.eq? then
      let fn := lhs.cleanupAnnotations.getAppFn
      if fn.isConstOf ``AtomSep.MachineRegs.sp then
        hspId? := some (mkIdent decl.userName)
        spExpr? := some rhs.cleanupAnnotations
      else if fn.isConstOf ``AtomSep.MachineRegs.x19 then
        hrcId? := some (mkIdent decl.userName); rcRegStr := "x19"
        if rhs.cleanupAnnotations.isAppOfArity ``AtomSep.ObjLink.LinkPlacement.atomAddr 2 then
          plExpr? := some (rhs.cleanupAnnotations.getArg! 0)
      else if fn.isConstOf ``AtomSep.MachineRegs.x20 then
        hrcId? := some (mkIdent decl.userName); rcRegStr := "x20"
        if rhs.cleanupAnnotations.isAppOfArity ``AtomSep.ObjLink.LinkPlacement.atomAddr 2 then
          plExpr? := some (rhs.cleanupAnnotations.getArg! 0)
      else if fn.isConstOf ``AtomSep.MachineRegs.x21 then
        hrcId? := some (mkIdent decl.userName); rcRegStr := "x21"
        if rhs.cleanupAnnotations.isAppOfArity ``AtomSep.ObjLink.LinkPlacement.atomAddr 2 then
          plExpr? := some (rhs.cleanupAnnotations.getArg! 0)
      else if fn.isConstOf ``AtomSep.MachineRegs.x8 then
        hcntId? := some (mkIdent decl.userName); cntRegStr := "x8"
      else if fn.isConstOf ``AtomSep.MachineRegs.x10 then
        hcntId? := some (mkIdent decl.userName); cntRegStr := "x10"
    else if ty.getAppFn.isConstOf vStateNm && ty.getAppNumArgs == 3 then
      hvDecl? := some decl
      s0Expr? := some (ty.getArg! 1)
      s1Expr? := some (ty.getArg! 2)
    else if ty.isForall then
      let mut inner := ty
      while inner.isForall do inner := inner.bindingBody!
      if inner.cleanupAnnotations.getAppFn.isConstOf ``AtomSep.Reaches then
        hcontId? := some (mkIdent decl.userName)
  let some hspId := hspId? | throwError "prove_kyber_keccak24: missing hsp hypothesis"
  let some hrcId := hrcId? | throwError "prove_kyber_keccak24: missing hrc hypothesis (x19/x20/x21)"
  let some hcntId := hcntId? | throwError "prove_kyber_keccak24: missing hcnt hypothesis (x8/x10)"
  let some hvDecl := hvDecl? | throwError "prove_kyber_keccak24: missing hv hypothesis"
  let some hcontId := hcontId? | throwError "prove_kyber_keccak24: missing hcont hypothesis"
  let some spExpr := spExpr? | throwError "prove_kyber_keccak24: missing sp expression"
  let some s0Expr := s0Expr? | throwError "prove_kyber_keccak24: missing s0 expression"
  let some s1Expr := s1Expr? | throwError "prove_kyber_keccak24: missing s1 expression"
  let hvId := mkIdent hvDecl.userName
  let spId := mkIdent (if spExpr.isFVar then (lctx.get! spExpr.fvarId!).userName else `sp)
  let plId := mkIdent (match plExpr? with | some e => if e.isFVar then (lctx.get! e.fvarId!).userName else `pl | none => `pl)
  let s0Id := mkIdent (if s0Expr.isFVar then (lctx.get! s0Expr.fvarId!).userName else `s0)
  let s1Id := mkIdent (if s1Expr.isFVar then (lctx.get! s1Expr.fvarId!).userName else `s1)
  -- Unfold vState (following abbrevs like decK0VState := encK0VState), mem, exitMem
  let mut vBody ← instantiateMVars hvDecl.type
  let mut vUnfoldIds : Array Ident := #[vStateId]
  while !vBody.cleanupAnnotations.isAppOfArity ``And 2 do
    let fn := vBody.cleanupAnnotations.getAppFn
    if fn.isConst then
      let cn := fn.constName!
      if cn != vStateNm then vUnfoldIds := vUnfoldIds.push (mkCIdent cn)
      vBody ← Meta.unfoldDefinition vBody
    else break
  let mut vEntries : Array (Name × Nat) := #[]
  for eqE in collectAndList vBody #[] do
    if let some (_, lhs, rhs) := eqE.eq? then
      let vNm := lhs.cleanupAnnotations.getAppFn.constName!.getString!
      let some lane := evalGroundNatLit? (rhs.cleanupAnnotations.getArg! 2)
        | throwError "prove_kyber_keccak24: bad dualLane index in {rhs}"
      vEntries := vEntries.push (Name.mkSimple vNm, lane)
  let memBody ← Meta.unfoldDefinition (mkApp3 (mkConst memNm) spExpr s0Expr s1Expr)
  let mut memPtsOffs : Array Nat := #[]
  for seg in collectSepList memBody #[] do
    if seg.isAppOfArity ``AtomSep.ptsTo 3 then
      if let some off := extractSpOff? (seg.getArg! 0) then
        memPtsOffs := memPtsOffs.push off
  let exitBody ← Meta.unfoldDefinition (mkApp3 (mkConst exitMemNm) spExpr s0Expr s1Expr)
  let mut exitPts : Array (Nat × Nat) := #[]
  let mut exitUninitOffs : Array Nat := #[]
  for seg in collectSepList exitBody #[] do
    if seg.isAppOfArity ``AtomSep.ptsTo 3 then
      if let some off := extractSpOff? (seg.getArg! 0) then
        let val := (seg.getArg! 2).cleanupAnnotations
        let some lane := evalGroundNatLit? ((val.getArg! 0).cleanupAnnotations.getArg! 2)
          | throwError "prove_kyber_keccak24: bad dualLane index in exitMem {val}"
        exitPts := exitPts.push (off, lane)
    else if seg.isAppOfArity ``AtomSep.ptsToUninit 2 then
      if let some off := extractSpOff? (seg.getArg! 0) then
        exitUninitOffs := exitUninitOffs.push off
  let backUninitOffs := exitPts.filterMap fun (off, _) =>
    if memPtsOffs.contains off then none else some off
  -- Resolve keep/branch/static-keep identifiers
  let isX8 := cntRegStr == "x8"
  let keepId := mkCIdent (if isX8 then ``KeccakKeepX8X9 else ``KeccakKeepX10X11)
  let keepReflId := mkCIdent (if isX8 then ``KeccakKeepX8X9_refl else ``KeccakKeepX10X11_refl)
  let keepTransId := mkCIdent (if isX8 then ``KeccakKeepX8X9_trans else ``KeccakKeepX10X11_trans)
  let rbEqPstId := mkCIdent (if isX8 then ``rb_eq_with_x8_pst else ``rb_eq_with_x10_pst)
  let staticKeepId := mkCIdent (
    match isX8, rcRegStr with
    | true, "x19" => ``keccakKeepX8X9_sp_x19
    | true, "x20" => ``keccakKeepX8X9_sp_x20
    | true, _ => ``keccakKeepX8X9_sp_x21
    | false, "x19" => ``keccakKeepX10X11_sp_x19
    | false, "x20" => ``keccakKeepX10X11_sp_x20
    | false, _ => ``keccakKeepX10X11_sp_x21)
  let rcFieldId := mkIdent (Name.mkSimple rcRegStr)
  let cntFieldId := mkIdent (Name.mkSimple cntRegStr)
  let stepLoopId := mkCIdent ``step_kyber_keccak24_loop
  let ld1rId := mkCIdent ``step_seg_keccakRc_ld1r
  let bind3Id := mkCIdent ``bind_regs_code3
  let uninitAtId := mkCIdent ``reaches_uninit16_at
  let rwLaneId := mkCIdent ``reaches_rw_sp_lane
  let finishId := mkCIdent ``finish_round_regs
  let add8Id := mkCIdent ``bv64_ofNat_8r_add8
  let bneId := mkCIdent ``bne_8r_ne_0xc0
  let rcAtomId := mkCIdent ``keccakRcAtom
  let dualLaneId := mkCIdent ``dualLane
  let rcConstsId := mkCIdent ``keccakRoundConstants
  -- Explicit unhygienic local identifiers shared across separate evalTactic calls
  let rId := mkIdent `_kr; let hrId := mkIdent `_khr; let hrLtId := mkIdent `_khrlt
  let s0R := mkIdent `_ks0; let s1R := mkIdent `_ks1
  let rbR := mkIdent `_krb; let rb1R := mkIdent `_krb1; let rb2R := mkIdent `_krb2
  let hrb2R := mkIdent `_khrb2; let rbFinR := mkIdent `_krbf; let hrbFinR := mkIdent `_khrbf
  let hstR := mkIdent `_khst; let hspR := mkIdent `_khsp; let hrcR := mkIdent `_khrc
  let hcntR := mkIdent `_khcnt; let hcnt1R := mkIdent `_khcnt1; let hpst1R := mkIdent `_khpst1
  let hvR := mkIdent `_khv; let hv1R := mkIdent `_khv1; let hcontR := mkIdent `_khcont
  let hrbR := mkIdent `_khrb; let hstepR := mkIdent `_khstep; let hsimdR := mkIdent `_khsimd
  let hneR := mkIdent `_khne
  let hspOrigR := mkIdent `_khspOrig; let hrcOrigR := mkIdent `_khrcOrig
  -- 1. Apply step_kyber_keccak24_loop -> 3 goals (round, branch-back, branch-exit)
  evalTactic (← `(tactic|
    refine $stepLoopId $atomId $bodyEnd $loopLen
      ($memId $spId) ($exitMemId $spId) $vStateId $keepId
      (fun r => r.sp = $spId ∧ r.$rcFieldId = ($plId).atomAddr ($rcAtomId).id)
      (fun r => r.$cntFieldId)
      $keepTransId $staticKeepId
      (fun $rId $hrId $s0R $s1R $rbR _ _ $hstR $hcntR $hvR $hcontR => ?_)
      (fun $rId $hrLtId $s0R $s1R $rb1R _ _ $hcnt1R $hpst1R $hv1R $hcontR => ?_)
      (fun $s0R $s1R $rb1R _ _ $hcnt1R $hpst1R $hv1R $hcontR => ?_)
      $s0Id $s1Id ⟨$hspId, $hrcId⟩ $hcntId $hvId $hcontId))
  let [gRound, gBack, gExit] ← getGoals
    | throwError "prove_kyber_keccak24: expected 3 subgoals from step_kyber_keccak24_loop"
  -- 2. Solve Goal 1 (Round body) into a fresh mvar so we can rewrite quadratic
  -- `word32OfBytesLE atom.bytes off = w` rfl proofs to `O(log K)` `CodeWordTree` lookups.
  let atomNm ← resolveGlobalConstNoOverload atomId
  let atomExpr := mkConst atomNm
  let wtInfo? ← Lean.withExporting (isExporting := false) do
    if let some (wtAtomNm, words, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomExpr then
      let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomExpr tExpr nWords
      pure (some (mkConst defNm, mkConst okNm, words, nWords))
    else
      pure none
  let mRound ← gRound.withContext do
    mkFreshExprSyntheticOpaqueMVar (← gRound.getType) (← gRound.getTag)
  setGoals [mRound.mvarId!]
  evalTactic (← `(tactic| cases $hstR:ident with | intro $hspR:ident $hrcR:ident => ?_))
  let mut vHypIds : Array Ident := #[]
  for i in [0 : vEntries.size - 1] do
    let hid := mkIdent (Name.mkSimple s!"_kvh{i}")
    vHypIds := vHypIds.push hid
    evalTactic (← `(tactic| cases $hvR:ident with | intro $hid:ident $hvR:ident => ?_))
  vHypIds := vHypIds.push hvR
  evalTactic (← `(tactic| have $hspOrigR:ident : ($rbR).sp = $spId := $hspR))
  evalTactic (← `(tactic| have $hrcOrigR:ident : ($rbR).$rcFieldId = ($plId).atomAddr ($rcAtomId).id := $hrcR))
  let mut simdFields : Array (TSyntax `Lean.Parser.Term.structInstField) := #[]
  for (vNm, lane) in vEntries do
    let laneLit := Syntax.mkNumLit (toString lane)
    let fld ← `(Lean.Parser.Term.structInstField| $(mkIdent vNm):ident := $dualLaneId $s0R $s1R $laneLit)
    simdFields := simdFields.push fld
  let rbFields : Array (TSyntax `Lean.Parser.Term.structInstField) := #[
    ← `(Lean.Parser.Term.structInstField| sp := $spId),
    ← `(Lean.Parser.Term.structInstField| $rcFieldId:ident := ($plId).atomAddr ($rcAtomId).id),
    ← `(Lean.Parser.Term.structInstField| $cntFieldId:ident := BitVec.ofNat 64 (8 * $rId)),
    ← `(Lean.Parser.Term.structInstField| simd := { ($rbR).simd with $simdFields,* })
  ]
  let substTacs : Array (TSyntax `tactic) ← vHypIds.mapM fun hid => `(tactic| subst $hid:ident)
  evalTactic (← `(tactic|
    have $hrbR:ident : $rbR = { $rbR with $rbFields,* } := by
      cases $rbR:ident with
      | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _simd =>
        cases _simd
        dsimp only at *
        subst $hspR:ident; subst $hrcR:ident; subst $hcntR:ident
        $substTacs*
        rfl))
  evalTactic (← `(tactic| rw [$hrbR:term]; clear $hrbR:ident; unfold $memId))
  evalTactic (← `(tactic| sym_keccak_seg $atomId $lenId $norelId $alignId $hsp16Id to $ld1rOff))
  evalTactic (← `(tactic|
    refine $ld1rId:term $lenId $norelId $alignId (by decide) (by decide) rfl
      (rnBits := BitVec.ofNat 5 $rnBits) (rm := BitVec.ofNat 5 $rm) (vt := BitVec.ofNat 5 $vt)
      ?_ $hrId rfl ?_))
  let [gLd1rDec, gPostLd1r] ← getGoals
    | throwError "prove_kyber_keccak24: expected 2 subgoals from step_seg_keccakRc_ld1r"
  setGoals [gLd1rDec]
  let ld1rOffNat := ld1rOff.getNat
  match wtInfo? with
  | some (treeConst, treeOkConst, words, nWords) =>
    if let some (some wBv) := words[ld1rOffNat / 4]? then
      gLd1rDec.withContext do
        let tgt ← instantiateMVars (← gLd1rDec.getType)
        let some (_, _, rhs) := tgt.cleanupAnnotations.eq?
          | throwError "prove_kyber_keccak24: unexpected ld1r decode goal {tgt}"
        let prf ← mkDecodeFromTreeProof atomExpr treeConst treeOkConst nWords ld1rOffNat wBv rhs
        gLd1rDec.assign prf
    else
      evalTactic (← `(tactic| decide +kernel))
  | none =>
    evalTactic (← `(tactic| decide +kernel))
  setGoals [gPostLd1r]
  evalTactic (← `(tactic| sym_keccak_seg $atomId $lenId $norelId $alignId $hsp16Id to $bodyEnd))
  evalTactic (← `(tactic| refine $bind3Id:term fun $rbFinR $hrbFinR => ?_))
  for off in exitUninitOffs do
    let offLit := Syntax.mkNumLit (toString off)
    evalTactic (← `(tactic| try refine $uninitAtId:term ($spId + ($offLit : BitVec 64)) ?_))
  for (off, lane) in exitPts do
    let offLit := Syntax.mkNumLit (toString off)
    let hwId := hwRoundLaneIdent lane
    evalTactic (← `(tactic| refine $rwLaneId:term ($spId + ($offLit : BitVec 64)) _ ($hwId $s0R $s1R (($rcConstsId).getD $rId 0#64)) ?_))
  let mut vTuple : Term := ← `($(hwRoundLaneIdent vEntries.back!.2) $s0R $s1R _)
  for i in [0 : vEntries.size - 1] do
    let idx := vEntries.size - 2 - i
    let hwId := hwRoundLaneIdent vEntries[idx]!.2
    vTuple ← `(And.intro ($hwId $s0R $s1R _) $vTuple)
  evalTactic (← `(tactic|
    refine $finishId (by unfold $exitMemId; sep_perm)
      ($hcontR $rbFinR
        (by rw [$hrbFinR:term]; unfold $keepId; mlkem_keep_close)
        (by rw [$hrbFinR:term]; dsimp only; rw [$add8Id:term])
        (by rw [$hrbFinR:term]; dsimp only; rw [$add8Id:term])
        (by rw [$hrbFinR:term]; exact $vTuple))))
  gRound.withContext do
    let prf ← instantiateMVars mRound
    let prfFast ← match wtInfo? with
      | some (treeConst, treeOkConst, _, nWords) =>
        (rewriteWord32WithTree atomNm atomExpr treeConst treeOkConst nWords prf).run
      | none => pure prf
    gRound.assign prfFast
  let vUnfoldTacs : Array (TSyntax `tactic) ← vUnfoldIds.mapM fun id => `(tactic| dsimp only [$id:term] at $hv1R:ident ⊢)
  -- 3. Solve Goal 2 (Branch-back)
  setGoals [gBack]
  evalTactic (← `(tactic| rw [$rbEqPstId:term $hcnt1R $hpst1R]; sym_branch $hneR))
  let [gBackTaken, gBackFall] ← getGoals
    | throwError "prove_kyber_keccak24: expected 2 branch-back subgoals"
  setGoals [gBackTaken]
  evalTactic (← `(tactic| refine $bind3Id:term fun $rb2R $hrb2R => ?_))
  evalTactic (← `(tactic| unfold $exitMemId; simp only [AtomSep.sepConj_assoc]))
  for off in backUninitOffs do
    let offLit := Syntax.mkNumLit (toString off)
    evalTactic (← `(tactic| refine $uninitAtId:term ($spId + ($offLit : BitVec 64)) ?_))
  evalTactic (← `(tactic|
    have $hstepR:ident := $hcontR $rb2R (by rw [$hrb2R:term]; exact $keepReflId _) (by rw [$hrb2R:term])
      (by have $hsimdR:ident : ($rb2R).simd = ($rb1R).simd := (by rw [$hrb2R:term])
          $vUnfoldTacs*
          rwa [$hsimdR:term])))
  evalTactic (← `(tactic| rw [BitVec.add_zero]; exact AtomSep.Reaches.mono_pre (by unfold $memId; sep_perm) $hstepR))
  setGoals [gBackFall]
  evalTactic (← `(tactic| exfalso; exact $bneId $hrLtId $hneR))
  -- 4. Solve Goal 3 (Branch-exit)
  setGoals [gExit]
  evalTactic (← `(tactic| (
    rw [$rbEqPstId:term $hcnt1R $hpst1R]
    sym_branch $hneR
    refine $bind3Id:term fun $rb2R $hrb2R => AtomSep.Reaches.mono_pre (by sep_perm)
      ($hcontR $rb2R (by rw [$hrb2R:term]; exact $keepReflId _) (by rw [$hrb2R:term])
        (by have $hsimdR:ident : ($rb2R).simd = ($rb1R).simd := (by rw [$hrb2R:term])
            $vUnfoldTacs*
            rwa [$hsimdR:term])))))

end MetaTactics

end LibsignalBinary.Proofs.Crypto.MlKem.AutoKyberKeccakEngine
