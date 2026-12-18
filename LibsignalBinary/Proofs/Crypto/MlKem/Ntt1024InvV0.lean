/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.InvNtt -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine
import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0
public meta import Lean
public meta import ProofLib
meta import GeneratedLean.CryptoAtoms
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Step -- proof-setup: allow-public-import
public meta import LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvSlice -- proof-setup: allow-public-import
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.AutoMlKemEngine
meta import LibsignalBinary.Proofs.Crypto.MlKem.KyberSampleKeccak0

/-!
# Kyber-1024 `encapsulate` `v` Unrolled `InvNTT` (`len = 8..128 + Barrett`) (`Ntt1024InvV0`)

Proves the 823-instruction relocation-free unrolled `invert_ntt_montgomery` slice
(`kyberEncapsNeonAtom +0x9c9c..+0xa978`, `subAtom 4203..4205`) via
3-segment stage-folded symbolic execution for Round-3 Kyber-1024
(`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp Reaches MachineRegs regsOwn ptsToU128 ptsToUninit)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open CryptoGames.MLKEM (Poly16 neonInvNttStage16 neonInvNttMontgomery16)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (dup8x16)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024Base (
  kyberEncapsNeonAtom kyberEncapsNeonAtom_bytes_len subAtom uninitSlots
)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvBase (polyVecSlots)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvUnrolledSpec (
  Vec32 vec32Slots polyVecSlots_eq_vec32Slots
  stage8Vec32 stage16Vec32 stage32Vec32 stage64Vec32 stage128Vec32 barrettVec32
  invUnrolledVec32 invUnrolledVec32_ofPoly_eq
)
open LibsignalBinary.Proofs.Crypto.MlKem.AutoInvNttEngine (
  reaches_cps_subslice_inline reaches_bupd_body
)

/-- GPRs preserved across `kyberEncapsNeonAtom +0x9118..+0xa978`. -/
@[expose] def EncVUnrolledRegsPreserved (rb0 rb : MachineRegs) : Prop :=
  rb.x3 = rb0.x3 ∧ rb.x4 = rb0.x4 ∧ rb.x5 = rb0.x5 ∧ rb.x6 = rb0.x6 ∧ rb.x7 = rb0.x7 ∧
  rb.x10 = rb0.x10 ∧ rb.x11 = rb0.x11 ∧ rb.x12 = rb0.x12 ∧ rb.x13 = rb0.x13 ∧ rb.x14 = rb0.x14 ∧
  rb.x15 = rb0.x15 ∧ rb.x16 = rb0.x16 ∧ rb.x17 = rb0.x17 ∧ rb.x18 = rb0.x18 ∧ rb.x20 = rb0.x20 ∧
  rb.x21 = rb0.x21 ∧ rb.x22 = rb0.x22 ∧ rb.x23 = rb0.x23 ∧ rb.x24 = rb0.x24 ∧ rb.x25 = rb0.x25 ∧
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧ rb.x29 = rb0.x29 ∧ rb.x30 = rb0.x30 ∧
  rb.sp = rb0.sp

theorem EncVUnrolledRegsPreserved_refl (rb : MachineRegs) : EncVUnrolledRegsPreserved rb rb := by
  simp [EncVUnrolledRegsPreserved]

theorem EncVUnrolledRegsPreserved_trans {a b c : MachineRegs}
    (h1 : EncVUnrolledRegsPreserved a b) (h2 : EncVUnrolledRegsPreserved b c) : EncVUnrolledRegsPreserved a c := by
  simp only [EncVUnrolledRegsPreserved] at h1 h2 ⊢; simp only [h2, h1, and_self]

/-! ## Fast Balanced-Tree Memory Lens & `CodeWordTree` Stepper (shared with `Ntt1024InvV1`/`V2`) -/

/-- `M` contains `ptsToU128 a .full v` inside a balanced `∗`-tree. -/
@[expose] def HasU128 (a : BitVec 64) (v : BitVec 128) (M : SepProp) : Prop :=
  ∃ Rest, M = ptsToU128 a .full v ∗ Rest

theorem hasU128_here (a : BitVec 64) (v : BitVec 128) :
    HasU128 a v (ptsToU128 a .full v) :=
  ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm⟩

theorem hasU128_left {a : BitVec 64} {v : BitVec 128} {L R : SepProp}
    (h : HasU128 a v L) : HasU128 a v (L ∗ R) := by
  rcases h with ⟨Rest, rfl⟩
  exact ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _⟩

theorem hasU128_right {a : BitVec 64} {v : BitVec 128} {L R : SepProp}
    (h : HasU128 a v R) : HasU128 a v (L ∗ R) := by
  rcases h with ⟨Rest, rfl⟩
  exact ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm⟩

/-- Updating `ptsToU128 a .full _` or `ptsToUninit a 16` inside `M` to `ptsToU128 a .full v` yields `M'`. -/
@[expose] def SetU128 (a : BitVec 64) (v : BitVec 128) (M M' : SepProp) : Prop :=
  (∃ oldV Rest, M = ptsToU128 a .full oldV ∗ Rest ∧ M' = ptsToU128 a .full v ∗ Rest) ∨
  (∃ Rest, M = ptsToUninit a 16 ∗ Rest ∧ M' = ptsToU128 a .full v ∗ Rest)

theorem setU128_here (a : BitVec 64) (oldV v : BitVec 128) :
    SetU128 a v (ptsToU128 a .full oldV) (ptsToU128 a .full v) :=
  Or.inl ⟨oldV, AtomSep.emp, (AtomSep.sepConj_emp _).symm, (AtomSep.sepConj_emp _).symm⟩

theorem setU128_uninit (a : BitVec 64) (v : BitVec 128) :
    SetU128 a v (ptsToUninit a 16) (ptsToU128 a .full v) :=
  Or.inr ⟨AtomSep.emp, (AtomSep.sepConj_emp _).symm, (AtomSep.sepConj_emp _).symm⟩

theorem setU128_left {a : BitVec 64} {v : BitVec 128} {L L' R : SepProp}
    (h : SetU128 a v L L') : SetU128 a v (L ∗ R) (L' ∗ R) := by
  rcases h with ⟨oldV, Rest, rfl, rfl⟩ | ⟨Rest, rfl, rfl⟩
  · exact Or.inl ⟨oldV, Rest ∗ R, AtomSep.sepConj_assoc _ _ _, AtomSep.sepConj_assoc _ _ _⟩
  · exact Or.inr ⟨Rest ∗ R, AtomSep.sepConj_assoc _ _ _, AtomSep.sepConj_assoc _ _ _⟩

theorem setU128_right {a : BitVec 64} {v : BitVec 128} {L R R' : SepProp}
    (h : SetU128 a v R R') : SetU128 a v (L ∗ R) (L ∗ R') := by
  rcases h with ⟨oldV, Rest, rfl, rfl⟩ | ⟨Rest, rfl, rfl⟩
  · exact Or.inl ⟨oldV, L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm, (AtomSep.sepConj_left_comm _ _ _).symm⟩
  · exact Or.inr ⟨L ∗ Rest, (AtomSep.sepConj_left_comm _ _ _).symm, (AtomSep.sepConj_left_comm _ _ _).symm⟩

theorem reaches_eq_body_after_code {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C B1 B2 : SepProp} {post : BitVec 64 → SepProp}
    (h : B1 = B2)
    (hcont : Reaches onExit pc (C ∗ B2) post) :
    Reaches onExit pc (C ∗ B1) post := by
  rw [h]; exact hcont

theorem step_inv_ldr128_sp {onExit : ProcessOutcome → Prop} {M R : SepProp}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : Arm64.VReg} {sp imm : BitVec 64} {val : BitVec 128}
    {rb rb' : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.ldrSimd .Q128 vt (.Offset .sp imm)))
    (hsp_eq : rb.sp = sp)
    (hsp16 : sp.toNat % 16 = 0)
    (hrb' : rb.writeVReg128 vt val = rb')
    (hhas : HasU128 (sp + imm) val M)
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb' ∗ M ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq
  rcases hhas with ⟨Rest, hM⟩
  have hM' : M = AtomSep.ptsTo (rb.sp + imm) .full (Arm64.leBytes128 val) ∗ Rest := hM
  refine KyberSampleKeccak0.step_seg_ldr128_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4
    hw hdec hsp16 hrb' (dq := .full) (RAfter := Rest ∗ R)
    (by rw [hM', AtomSep.sepConj_assoc]) ?_
  rw [← AtomSep.sepConj_assoc (AtomSep.ptsTo _ _ _) Rest R, ← hM']
  exact hcont

theorem step_inv_str128_sp {onExit : ProcessOutcome → Prop} {M M' R : SepProp}
    {atom : AtomSep.ObjLink.CodeAtom} {pl : LinkPlacement} {len off off4 : Nat} {w : BitVec 32}
    {vt : Arm64.VReg} {sp imm : BitVec 64} {newVal : BitVec 128}
    {rb : MachineRegs} {post : BitVec 64 → SepProp}
    (hlen : atom.bytes.length = len) (hnorel : atom.relocs = [])
    (hal_atom : Nat.max atom.align 4 % 4 = 0)
    (hoff_al : off % 4 = 0) (hoff_bnd : off + 4 ≤ len) (hoff4 : off + 4 = off4)
    (hw : Arm64.word32OfBytesLE atom.bytes off = w)
    (hdec : Arm64.decode w = some (.strSimd .Q128 vt (.Offset .sp imm)))
    (hsp_eq : rb.sp = sp)
    (hsp16 : sp.toNat % 16 = 0)
    (hval : rb.readVReg128 vt = newVal)
    (hset : SetU128 (sp + imm) newVal M M')
    (hcont : Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off4)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M' ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (CodeAtomLoaded atom pl ∗ regsOwn rb ∗ M ∗ R) post := by
  subst hsp_eq
  rcases hset with ⟨oldV, Rest, hM, hM'⟩ | ⟨Rest, hM, hM'⟩
  · have hM1 : M = AtomSep.ptsTo (rb.sp + imm) .full (Arm64.leBytes128 oldV) ∗ Rest := hM
    have hM2 : M' = AtomSep.ptsTo (rb.sp + imm) .full (Arm64.leBytes128 newVal) ∗ Rest := hM'
    refine KyberSampleKeccak0.step_seg_str128_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4
      hw hdec hsp16 hval (RAfter := Rest ∗ R) (by rw [hM1, AtomSep.sepConj_assoc]) ?_
    rw [← AtomSep.sepConj_assoc (AtomSep.ptsTo _ _ _) Rest R, ← hM2]
    exact hcont
  · have hM2 : M' = AtomSep.ptsTo (rb.sp + imm) .full (Arm64.leBytes128 newVal) ∗ Rest := hM'
    refine KyberSampleKeccak0.step_seg_str128_uninit_sp hlen hnorel hal_atom hoff_al hoff_bnd hoff4
      hw hdec hsp16 hval (RAfter := Rest ∗ R) (by rw [hM, AtomSep.sepConj_assoc]) ?_
    rw [← AtomSep.sepConj_assoc (AtomSep.ptsTo _ _ _) Rest R, ← hM2]
    exact hcont

theorem evalPure_movz32_lit (pc : BitVec 64) (rd : BitVec 5) (imm16 : BitVec 16)
    (rb : MachineRegs) {v64 : BitVec 64}
    (hv : (imm16.zeroExtend 32).zeroExtend 64 = v64) :
    AtomSep.evalPureInstr? pc (.moveWide .W32 .MOVZ (.gpr rd) imm16 0) rb =
      some (pc + 4#64, rb.writeReg64 (.gpr rd) v64) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalMoveWidePure,
    AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg32]
  have ht : (imm16.zeroExtend 64 <<< 0).truncate 32 = imm16.zeroExtend 32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.shiftLeft_zero, BitVec.getLsbD_setWidth, hi,
      show i < 64 by omega, decide_true, Bool.true_and]
  rw [ht, hv]

theorem evalPure_add_imm64_lit (pc : BitVec 64) (rd rn : Arm64.Reg)
    (imm12 : BitVec 12) (sh : Bool) (rb : MachineRegs) {res : BitVec 64}
    (hres : rb.readReg64 rn + (if sh then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64) = res) :
    AtomSep.evalPureInstr? pc (.addSubImm .W64 .ADD rd rn imm12 sh) rb =
      some (pc + 4#64, rb.writeReg64 rd res) := by
  dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure, AtomSep.evalAddSubNoCarry,
    AtomSep.applyOptPState, AtomSep.MachineRegs.readReg, AtomSep.MachineRegs.writeReg]
  rw [hres]

theorem bv64_add_assoc_lit (x a b c : BitVec 64) (h : a + b = c) :
    (x + a) + b = x + c := by
  rw [BitVec.add_assoc, h]

/-! ### Fast `O(1)` `Arm64.decode` Header-Bypass Lemmas -/

private theorem inv_ite_true {α : Sort _} {c : Prop} [inst : Decidable c] (hc : c) (t e : α) :
    (if c then t else e) = t := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hc h

private theorem inv_ite_false {α : Sort _} {c : Prop} [inst : Decidable c] (hc : ¬c) (t e : α) :
    (if c then t else e) = e := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

private theorem inv_and_submask {u M V M' V' : BitVec 32}
    (hu : u &&& M = V) (hsub : M &&& M' = M') (hval : V &&& M' = V') :
    u &&& M' = V' := by
  calc u &&& M'
      = u &&& (M &&& M') := by rw [hsub]
    _ = (u &&& M) &&& M' := (BitVec.and_assoc u M M').symm
    _ = V &&& M' := by rw [hu]
    _ = V' := hval

private theorem inv_guard_false {u M V M' V' : BitVec 32}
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

private theorem inv_guard_eq_false {u M V C : BitVec 32}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false) :
    ¬((u == C) = true) := by
  intro heq
  have h1 : u = C := eq_of_beq heq
  rw [← h1, hu, beq_self_eq_true] at hdisj
  cases hdisj

private theorem inv_guard_and_false {u M V M' V' : BitVec 32} {b : Bool}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false) :
    ¬((((u &&& M') == V') && b) = true) := by
  intro heq
  rw [Bool.and_eq_true] at heq
  exact inv_guard_false hu hdisj heq.1

private theorem inv_guard_or_false {u M V M1 V1 M2 V2 : BitVec 32}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false) :
    ¬((((u &&& M1) == V1) || ((u &&& M2) == V2)) = true) := by
  intro heq
  rw [Bool.or_eq_true] at heq
  cases heq with
  | inl h1 => exact inv_guard_false hu hd1 h1
  | inr h2 => exact inv_guard_false hu hd2 h2

private theorem inv_ite_guard_false {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = e :=
  inv_ite_false (inv_guard_false hu hdisj) t e

private theorem inv_ite_guard_eq_false {α : Sort _} {u M V C : BitVec 32} {t e : α}
    (hu : u &&& M = V) (hdisj : ((C &&& M) == V) = false := by rfl) :
    (if (u == C) = true then t else e) = e :=
  inv_ite_false (inv_guard_eq_false hu hdisj) t e

private theorem inv_ite_guard_and_false {α : Sort _} {u M V M' V' : BitVec 32} {b : Bool} {t e : α}
    (hu : u &&& M = V) (hdisj : ((V &&& M') == (V' &&& M)) = false := by rfl) :
    (if (((u &&& M') == V') && b) = true then t else e) = e :=
  inv_ite_false (inv_guard_and_false hu hdisj) t e

private theorem inv_ite_guard_or_false {α : Sort _} {u M V M1 V1 M2 V2 : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hd1 : ((V &&& M1) == (V1 &&& M)) = false := by rfl)
    (hd2 : ((V &&& M2) == (V2 &&& M)) = false := by rfl) :
    (if (((u &&& M1) == V1) || ((u &&& M2) == V2)) = true then t else e) = e :=
  inv_ite_false (inv_guard_or_false hu hd1 hd2) t e

private theorem inv_ite_guard_true {α : Sort _} {u M V M' V' : BitVec 32} {t e : α}
    (hu : u &&& M = V)
    (hsub : (M &&& M' == M') = true := by rfl)
    (hval : (V &&& M' == V') = true := by rfl) :
    (if ((u &&& M') == V') = true then t else e) = t :=
  inv_ite_true (by rw [inv_and_submask hu (eq_of_beq hsub) (eq_of_beq hval), beq_self_eq_true]) t e

local macro "inv_step_decode_false " hu:ident : tactic =>
  `(tactic|
    first
    | rw [inv_ite_guard_false $hu]
    | rw [inv_ite_guard_eq_false $hu]
    | rw [inv_ite_guard_and_false $hu]
    | rw [inv_ite_guard_or_false $hu])

private theorem decode_of_simdLdstUnsigned {u : BitVec 32}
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
  repeat inv_step_decode_false hu
  rw [inv_ite_guard_true hu]
  rfl

theorem decode_simdLdstUnsigned_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x3f000000#32 = 0x3d000000#32)
    (hf : (match Arm64.decodeSimdLoadStoreType (u.extractLsb' 30 2).toNat (u.extractLsb' 22 2).toNat with
      | some (isLoad, sz, scale) =>
        let offset : BitVec 64 := ((u.extractLsb' 10 12).zeroExtend 64) <<< scale
        let addr := Arm64.AddrMode.Offset (Arm64.Reg.fromSPBits (u.extractLsb' 5 5)) offset
        if isLoad then some (.ldrSimd sz (u.extractLsb' 0 5) addr)
        else some (.strSimd sz (u.extractLsb' 0 5) addr)
      | none => none) = some inst) :
    Arm64.decode u = some inst :=
  (decode_of_simdLdstUnsigned hu).trans hf

private theorem decode_of_simdImmShift {u : BitVec 32}
    (hu : u &&& 0x9f800400#32 = 0x0f000400#32) :
    Arm64.decode u =
      some (.simdImmShift (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 19 4) (u.extractLsb' 16 3) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) := by
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat inv_step_decode_false hu
  rw [inv_ite_guard_true hu]

theorem decode_simdImmShift_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f800400#32 = 0x0f000400#32)
    (hf : some (.simdImmShift (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 19 4) (u.extractLsb' 16 3) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst :=
  (decode_of_simdImmShift hu).trans hf

private theorem decode_of_simdInsDup {u : BitVec 32}
    (hu : u &&& 0x9fe08400#32 = 0x0e000400#32) :
    Arm64.decode u =
      some (.simdInsDup (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 16 5) (u.extractLsb' 11 4) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) := by
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat inv_step_decode_false hu
  rw [inv_ite_guard_true hu]

theorem decode_simdInsDup_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9fe08400#32 = 0x0e000400#32)
    (hf : some (.simdInsDup (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 16 5) (u.extractLsb' 11 4) (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst :=
  (decode_of_simdInsDup hu).trans hf

private theorem decode_of_simdThreeSame {u : BitVec 32}
    (hu : u &&& 0x9f200400#32 = 0x0e200400#32) :
    Arm64.decode u =
      some (.simdThreeSame (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) := by
  dsimp (config := { iota := false, proj := false }) only [Arm64.decode]
  repeat inv_step_decode_false hu
  rw [inv_ite_guard_true hu]

theorem decode_simdThreeSame_eq {u : BitVec 32} {inst : Arm64.Instr}
    (hu : u &&& 0x9f200400#32 = 0x0e200400#32)
    (hf : some (.simdThreeSame (u.getLsbD 30) (u.getLsbD 29)
        (u.extractLsb' 22 2) (u.extractLsb' 16 5) (u.extractLsb' 11 5)
        (u.extractLsb' 5 5) (u.extractLsb' 0 5)) = some inst) :
    Arm64.decode u = some inst :=
  (decode_of_simdThreeSame hu).trans hf

section FastInvMeta

open Lean Meta Elab Tactic

private meta def mkRawBv64 (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 64) (mkRawNatLit n)

private meta def mkRawBv32 (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 32) (mkRawNatLit n)

private meta def mkRawBv5 (n : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 5) (mkRawNatLit n)

private meta def evalGroundNat? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  if let some n := c.rawNatLit? then some n
  else if c.isAppOfArity ``OfNat.ofNat 3 then (c.getArg! 1).cleanupAnnotations.rawNatLit?
  else none

private meta def evalGroundBv? (e : Expr) : Option (Nat × Nat) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``BitVec.ofNat 2 then
    match evalGroundNat? (c.getArg! 0), evalGroundNat? (c.getArg! 1) with
    | some w, some v => some (w, v % (2 ^ w))
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    let ty := (c.getArg! 0).cleanupAnnotations
    if ty.isAppOfArity ``BitVec 1 then
      match evalGroundNat? (ty.getArg! 0), evalGroundNat? (c.getArg! 1) with
      | some w, some v => some (w, v % (2 ^ w))
      | _, _ => none
    else none
  else none

private meta def extractSpAddOff? (spExpr addr : Expr) : Option Nat :=
  let c := addr.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 &&
     (c.getArg! 4).cleanupAnnotations == spExpr.cleanupAnnotations then
    match evalGroundBv? (c.getArg! 5) with
    | some (64, off) => some off
    | _ => none
  else none

private meta partial def buildBalSepTree (xs : Array Expr) (lo hi : Nat) : Expr :=
  if hi - lo ≤ 1 then xs[lo]!
  else
    let mid := lo + (hi - lo) / 2
    mkApp2 (mkConst ``AtomSep.sepConj) (buildBalSepTree xs lo mid) (buildBalSepTree xs mid hi)

/-- Rearrange `C ∗ B` into `C ∗ regsOwn rb ∗ M_bal ∗ R_frame` where `M_bal` is a balanced binary
    tree of all `ptsToU128 (sp + off) .full v` / `ptsToUninit (sp + off) 16` stack slots with
    canonical `BitVec.ofNat 64` addresses. -/
elab "mlkem_bal_mem" : tactic => do
  let g0 ← getMainGoal
  let g1 ← AtomSep.SymExecImpl.normGoalRegsInPlace g0 (etaBareFVar := false)
  let gNext ← g1.withContext <| AtomSep.SepTacImpl.withSepRecDepth do
    let tgt := (← instantiateMVars (← g1.getType)).cleanupAnnotations
    unless tgt.isAppOfArity ``Reaches 4 do
      throwError "mlkem_bal_mem: expected `Reaches` goal"
    let onExit := tgt.getArg! 0
    let pc := tgt.getArg! 1
    let P := tgt.getArg! 2
    let post := tgt.getArg! 3
    let pC := P.cleanupAnnotations
    unless pC.isAppOfArity ``AtomSep.sepConj 2 do
      throwError "mlkem_bal_mem: expected `C ∗ B`"
    let cExpr := pC.getArg! 0
    let bExpr := pC.getArg! 1
    let flat ← AtomSep.flattenSepConj bExpr
    let mut regsExpr? : Option Expr := none
    let mut spExpr? : Option Expr := none
    for a in flat.atoms do
      let ac := a.cleanupAnnotations
      if regsExpr?.isNone && ac.isAppOfArity ``regsOwn 1 then
        regsExpr? := some a
        let rbC := (ac.getArg! 0).cleanupAnnotations
        if rbC.isAppOfArity ``MachineRegs.mk 35 then
          spExpr? := some (rbC.getArg! 31)
    let some regsExpr := regsExpr? | throwError "mlkem_bal_mem: `regsOwn` not found"
    let some spExpr := spExpr? | throwError "mlkem_bal_mem: `MachineRegs.mk` not unpacked"
    let mut origLeaves : Array Expr := #[]
    let mut canonLeaves : Array Expr := #[]
    let mut frameAtoms : Array Expr := #[]
    let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let addInst ← synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
    let nat16 ← mkAppOptM ``OfNat.ofNat #[mkConst ``Nat, mkNatLit 16, none]
    for a in flat.atoms do
      if a == regsExpr then continue
      let ac := a.cleanupAnnotations
      if ac.isAppOfArity ``ptsToU128 3 &&
         (ac.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origLeaves := origLeaves.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          canonLeaves := canonLeaves.push (mkApp3 (mkConst ``ptsToU128) addrC (mkConst ``AtomSep.Dfrac.full) (ac.getArg! 2))
          continue
      if ac.isAppOfArity ``ptsToUninit 2 && evalGroundNat? (ac.getArg! 1) == some 16 then
        if let some off := extractSpAddOff? spExpr (ac.getArg! 0) then
          origLeaves := origLeaves.push a
          let addrC := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr (mkRawBv64 off)
          canonLeaves := canonLeaves.push (mkApp2 (mkConst ``ptsToUninit) addrC nat16)
          continue
      frameAtoms := frameAtoms.push a
    unless origLeaves.size > 0 && frameAtoms.size > 0 do
      throwError "mlkem_bal_mem: expected non-empty stack slots and frame"
    let mOrig := buildBalSepTree origLeaves 0 origLeaves.size
    let mCanon := buildBalSepTree canonLeaves 0 canonLeaves.size
    let (rFrame, _) := AtomSep.unflattenSepBig frameAtoms
    let bOrig := mkApp2 (mkConst ``AtomSep.sepConj) regsExpr (mkApp2 (mkConst ``AtomSep.sepConj) mOrig rFrame)
    let bCanon := mkApp2 (mkConst ``AtomSep.sepConj) regsExpr (mkApp2 (mkConst ``AtomSep.sepConj) mCanon rFrame)
    let some hPerm ← AtomSep.SepTacImpl.proveSepPermEq bExpr bOrig
      | throwError "mlkem_bal_mem: failed proving entry permutation"
    let hCanon ← mkExpectedTypeHint (← mkEqRefl bCanon) (← mkEq bOrig bCanon)
    let hEq ← mkEqTrans hPerm hCanon
    let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) cExpr bCanon
    let nextMVar ← mkFreshExprSyntheticOpaqueMVar (mkApp4 (mkConst ``Reaches) onExit pc nextPre post) (← g1.getTag)
    g1.assign (mkAppN (mkConst ``reaches_eq_body_after_code)
      #[onExit, pc, cExpr, bExpr, bCanon, post, hEq, nextMVar])
    return nextMVar.mvarId!
  replaceMainGoal [gNext]

private meta def mkWord32FromTreeProof (atomExpr treeConst treeOkConst : Expr)
    (nWords off : Nat) (wExpr : Expr) : MetaM Expr := do
  let offExpr := mkRawNatLit off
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

private meta partial def findHasU128? (spExpr targetAddr : Expr) (immNat : Nat) (M : Expr) :
    Option (Expr × Expr) :=
  let mc := M.cleanupAnnotations
  if mc.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mc.getArg! 0
    let r := mc.getArg! 1
    match findHasU128? spExpr targetAddr immNat l with
    | some (val, hL) => some (val, mkApp5 (mkConst ``hasU128_left) targetAddr val l r hL)
    | none =>
      match findHasU128? spExpr targetAddr immNat r with
      | some (val, hR) => some (val, mkApp5 (mkConst ``hasU128_right) targetAddr val l r hR)
      | none => none
  else if mc.isAppOfArity ``ptsToU128 3 &&
          (mc.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
    if extractSpAddOff? spExpr (mc.getArg! 0) == some immNat then
      let val := mc.getArg! 2
      some (val, mkApp2 (mkConst ``hasU128_here) targetAddr val)
    else none
  else none

private meta partial def findSetU128? (spExpr targetAddr newVal : Expr) (immNat : Nat) (M : Expr) :
    Option (Expr × Expr) :=
  let mc := M.cleanupAnnotations
  if mc.isAppOfArity ``AtomSep.sepConj 2 then
    let l := mc.getArg! 0
    let r := mc.getArg! 1
    match findSetU128? spExpr targetAddr newVal immNat l with
    | some (l', hL) =>
      some (mkApp2 (mkConst ``AtomSep.sepConj) l' r,
        mkApp6 (mkConst ``setU128_left) targetAddr newVal l l' r hL)
    | none =>
      match findSetU128? spExpr targetAddr newVal immNat r with
      | some (r', hR) =>
        some (mkApp2 (mkConst ``AtomSep.sepConj) l r',
          mkApp6 (mkConst ``setU128_right) targetAddr newVal l r r' hR)
      | none => none
  else if mc.isAppOfArity ``ptsToU128 3 &&
          (mc.getArg! 1).cleanupAnnotations.isConstOf ``AtomSep.Dfrac.full then
    if extractSpAddOff? spExpr (mc.getArg! 0) == some immNat then
      let oldVal := mc.getArg! 2
      let m' := mkApp3 (mkConst ``ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal
      some (m', mkApp3 (mkConst ``setU128_here) targetAddr oldVal newVal)
    else none
  else if mc.isAppOfArity ``ptsToUninit 2 then
    if extractSpAddOff? spExpr (mc.getArg! 0) == some immNat then
      let m' := mkApp3 (mkConst ``ptsToU128) targetAddr (mkConst ``AtomSep.Dfrac.full) newVal
      some (m', mkApp2 (mkConst ``setU128_uninit) targetAddr newVal)
    else none
  else none

private meta def evalFastGprPure? (pcCanon instExpr rbC : Expr) (f34 sv32 : Array Expr) :
    MetaM (Option (Expr × Expr)) := do
  let ic := instExpr.cleanupAnnotations
  if ic.isAppOfArity ``Arm64.Instr.moveWide 5 then
    let w := (ic.getArg! 0).cleanupAnnotations
    let op := (ic.getArg! 1).cleanupAnnotations
    let rd := (ic.getArg! 2).cleanupAnnotations
    let imm16 := ic.getArg! 3
    let hw := ic.getArg! 4
    unless w.isConstOf ``Arm64.RegWidth.W32 && op.isConstOf ``Arm64.MoveWideOp.MOVZ &&
           rd.isAppOfArity ``Arm64.Reg.gpr 1 && evalGroundNat? hw == some 0 do
      return none
    let rdBv := rd.getArg! 0
    let some (5, rdIdx) := evalGroundBv? rdBv | return none
    let some (16, immVal) := evalGroundBv? imm16 | return none
    let v64 := mkRawBv64 immVal
    let z32 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 16) (mkNatLit 32) imm16
    let z64 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 32) (mkNatLit 64) z32
    let hv ← mkExpectedTypeHint (← mkEqRefl v64) (← mkEq z64 v64)
    let rbNext := Ntt1024Step.mkRbGHelper rbC f34 sv32 rdIdx v64
    let hEval := mkAppN (mkConst ``evalPure_movz32_lit) #[pcCanon, rdBv, imm16, rbC, v64, hv]
    return some (rbNext, hEval)
  else if ic.isAppOfArity ``Arm64.Instr.addSubImm 6 then
    let w := (ic.getArg! 0).cleanupAnnotations
    let op := (ic.getArg! 1).cleanupAnnotations
    let rd := (ic.getArg! 2).cleanupAnnotations
    let rn := (ic.getArg! 3).cleanupAnnotations
    let imm12 := ic.getArg! 4
    let shE := (ic.getArg! 5).cleanupAnnotations
    unless w.isConstOf ``Arm64.RegWidth.W64 && op.isConstOf ``Arm64.AddSubOp.ADD &&
           rd.isAppOfArity ``Arm64.Reg.gpr 1 do
      return none
    let some (5, rdIdx) := evalGroundBv? (rd.getArg! 0) | return none
    let some (12, immVal) := evalGroundBv? imm12 | return none
    let sh ←
      if shE.isConstOf ``Bool.true then pure true
      else if shE.isConstOf ``Bool.false then pure false
      else return none
    let addVal := if sh then immVal * 4096 else immVal
    let addBv := mkRawBv64 addVal
    let z64 := mkApp3 (mkConst ``BitVec.zeroExtend) (mkNatLit 12) (mkNatLit 64) imm12
    let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let addInst ← synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
    let lhsSum := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst
      (mkApp2 (mkConst ``MachineRegs.readReg64) rbC rn)
      (mkApp5 (mkConst ``ite [Level.one]) bv64Ty
        (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) shE (mkConst ``Bool.true))
        (mkApp2 (mkConst ``instDecidableEqBool) shE (mkConst ``Bool.true))
        (← mkAppM ``HShiftLeft.hShiftLeft #[z64, mkNatLit 12]) z64)
    let (res, hres) ←
      if rn.isConstOf ``Arm64.Reg.sp then
        let spExpr := f34[31]!
        let res := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr addBv
        pure (res, ← mkExpectedTypeHint (← mkEqRefl res) (← mkEq lhsSum res))
      else if rn.isAppOfArity ``Arm64.Reg.gpr 1 then
        let some (5, rnIdx) := evalGroundBv? (rn.getArg! 0) | return none
        let curVal := f34[rnIdx]!
        let curC := curVal.cleanupAnnotations
        if curC.isAppOfArity ``HAdd.hAdd 6 then
          let baseE := curC.getArg! 4
          if let some (64, oldOff) := evalGroundBv? (curC.getArg! 5) then
            let newOff := (oldOff + addVal) % (2 ^ 64)
            let newOffBv := mkRawBv64 newOff
            let res := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst baseE newOffBv
            let oldOffBv := curC.getArg! 5
            let sumL := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst oldOffBv addBv
            let hOff ← mkExpectedTypeHint (← mkEqRefl newOffBv) (← mkEq sumL newOffBv)
            let hAssoc := mkApp5 (mkConst ``bv64_add_assoc_lit) baseE oldOffBv addBv newOffBv hOff
            let hres ← mkExpectedTypeHint hAssoc (← mkEq lhsSum res)
            pure (res, hres)
          else
            let res := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst curVal addBv
            pure (res, ← mkExpectedTypeHint (← mkEqRefl res) (← mkEq lhsSum res))
        else
          let res := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst curVal addBv
          pure (res, ← mkExpectedTypeHint (← mkEqRefl res) (← mkEq lhsSum res))
      else return none
    let rbNext := Ntt1024Step.mkRbGHelper rbC f34 sv32 rdIdx res
    let hEval := mkAppN (mkConst ``evalPure_add_imm64_lit)
      #[pcCanon, rd, rn, imm12, shE, rbC, res, hres]
    return some (rbNext, hEval)
  else return none

private meta def mkFastDecodeProof (wU32 : UInt32) (wLit instExpr : Expr) : MetaM Expr := do
  let someInst := mkApp2 (mkConst ``Option.some [0]) (mkConst ``Arm64.Instr) instExpr
  if (wU32 &&& 0x3f000000) == 0x3d000000 then
    return mkAppN (mkConst ``decode_simdLdstUnsigned_eq)
      #[wLit, instExpr, ← mkEqRefl (mkRawBv32 0x3d000000), ← mkEqRefl someInst]
  else if (wU32 &&& 0x9f800400) == 0x0f000400 then
    return mkAppN (mkConst ``decode_simdImmShift_eq)
      #[wLit, instExpr, ← mkEqRefl (mkRawBv32 0x0f000400), ← mkEqRefl someInst]
  else if (wU32 &&& 0x9fe08400) == 0x0e000400 then
    return mkAppN (mkConst ``decode_simdInsDup_eq)
      #[wLit, instExpr, ← mkEqRefl (mkRawBv32 0x0e000400), ← mkEqRefl someInst]
  else if (wU32 &&& 0x9f200400) == 0x0e200400 then
    return mkAppN (mkConst ``decode_simdThreeSame_eq)
      #[wLit, instExpr, ← mkEqRefl (mkRawBv32 0x0e200400), ← mkEqRefl someInst]
  else
    mkExpectedTypeHint (← mkEqRefl someInst) (← mkEq (mkApp (mkConst ``Arm64.decode) wLit) someInst)

/-- Zero-`SepTree`, `CodeWordTree`-backed symbolic stepper for unrolled Kyber-1024 `InvNTT`
    atoms with balanced-tree memory `M` and `O(log K)` word fetches. -/
elab "sym_inv_fast" ppSpace atomId:ident ppSpace hlenId:ident ppSpace hnorelId:ident
    ppSpace halId:ident ppSpace hsp16Id:ident ppSpace "to" ppSpace stopStx:num : tactic => do
  let g0 ← getMainGoal
  let gFin ← AtomSep.SymExecImpl.withStepperRecDepth <| AtomSep.SymExecImpl.withDeepSliceMode do
    let atomNm ← resolveGlobalConstNoOverload atomId
    let atomConst := mkConst atomNm
    let (_, rawBytes) ← Ntt1024Step.extractConstAtomBytes atomNm
    let hlenPrf := mkConst (← resolveGlobalConstNoOverload hlenId)
    let hnorelPrf := mkConst (← resolveGlobalConstNoOverload hnorelId)
    let halPrf := mkConst (← resolveGlobalConstNoOverload halId)
    let stopOff := stopStx.getNat
    let segLen := rawBytes.size
    let segLenExpr := mkRawNatLit segLen
    let wtData ← Lean.withExporting (isExporting := false) do
      let some (wtAtomNm, _, tExpr, nWords) ← AtomSep.SymExecImpl.getAtomWordTreeData? atomConst
        | throwError "sym_inv_fast: failed building CodeWordTree for `{atomNm}`"
      let (defNm, okNm) ← AtomSep.SymExecImpl.ensureAtomWordTreeDecl wtAtomNm atomConst tExpr nWords
      pure (mkConst defNm, mkConst okNm, nWords)
    let (treeConst, treeOkConst, nWords) := wtData
    let decCacheRef ← IO.mkRef ({} : Std.HashMap UInt32 (Option (Expr × Expr)))
    let mut curGoal := g0
    let mut stepsDone := 0
    let bv64Ty := mkApp (mkConst ``BitVec) (mkRawNatLit 64)
    let addInst ← curGoal.withContext do
      synthInstance (mkApp3 (mkConst ``HAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty)
    while true do
      let (done, nextGoal) ← curGoal.withContext do
        let hsp16Prf ← match (← getLCtx).findFromUserName? hsp16Id.getId with
          | some d => pure d.toExpr
          | none => throwError "sym_inv_fast: hypothesis `{hsp16Id}` not found"
        let goalTy := (← instantiateMVars (← curGoal.getType)).cleanupAnnotations
        unless goalTy.isAppOfArity ``Reaches 4 do
          throwError "sym_inv_fast: expected `Reaches` goal"
        let onExit := goalTy.getArg! 0
        let pc := goalTy.getArg! 1
        let P := goalTy.getArg! 2
        let post := goalTy.getArg! 3
        let pcC := pc.cleanupAnnotations
        unless pcC.isAppOfArity ``HAdd.hAdd 6 do
          throwError "sym_inv_fast: unexpected PC `{pc}`"
        let baseExpr := pcC.getArg! 4
        let some (64, curOff) := evalGroundBv? (pcC.getArg! 5)
          | throwError "sym_inv_fast: non-ground PC offset in `{pc}`"
        if curOff ≥ stopOff then return (true, curGoal)
        unless curOff + 4 ≤ segLen do
          throwError "sym_inv_fast: offset {curOff} out of bounds ({segLen})"
        let pC := P.cleanupAnnotations
        unless pC.isAppOfArity ``AtomSep.sepConj 2 do
          throwError "sym_inv_fast: expected `CodeAtomLoaded ∗ regsOwn ∗ M ∗ R`"
        let ctxExpr := pC.getArg! 0
        let rest1 := (pC.getArg! 1).cleanupAnnotations
        unless ctxExpr.cleanupAnnotations.isAppOfArity ``CodeAtomLoaded 2 &&
               rest1.isAppOfArity ``AtomSep.sepConj 2 &&
               (rest1.getArg! 0).cleanupAnnotations.isAppOfArity ``regsOwn 1 do
          throwError "sym_inv_fast: malformed precondition at +{curOff}"
        let plExpr := ctxExpr.cleanupAnnotations.getArg! 1
        let rbC := (rest1.getArg! 0).cleanupAnnotations.getArg! 0 |>.cleanupAnnotations
        let rTail := (rest1.getArg! 1).cleanupAnnotations
        unless rbC.isAppOfArity ``MachineRegs.mk 35 &&
               (rbC.getArg! 34).cleanupAnnotations.isAppOfArity ``AtomSep.SimdRegs.mk 32 &&
               rTail.isAppOfArity ``AtomSep.sepConj 2 do
          throwError "sym_inv_fast: expected unpacked regs and `M ∗ R` at +{curOff}"
        let mTree := rTail.getArg! 0
        let rFrame := rTail.getArg! 1
        let (f34, sv32) := AtomSep.SymExecImpl.extractMachineRegsFields rbC
        let spExpr := f34[31]!
        let wU32 : UInt32 :=
          rawBytes[curOff]!.toUInt32 ||| (rawBytes[curOff + 1]!.toUInt32 <<< 8) |||
          (rawBytes[curOff + 2]!.toUInt32 <<< 16) ||| (rawBytes[curOff + 3]!.toUInt32 <<< 24)
        let wLit := mkRawBv32 wU32.toNat
        let offLit := mkRawNatLit curOff
        let off4Lit := mkRawNatLit (curOff + 4)
        let hw ← mkWord32FromTreeProof atomConst treeConst treeOkConst nWords curOff wLit
        let hoffAl ← mkDecideProof (← mkEq (← mkAppM ``HMod.hMod #[offLit, mkNatLit 4]) (mkNatLit 0))
        let hoffBnd ← mkDecideProof (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offLit, mkNatLit 4], segLenExpr])
        let hoff4 ← mkEqRefl off4Lit
        let nextPc := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst baseExpr (mkRawBv64 (curOff + 4))
        -- Fast path 1: Q128 stack load/store
        let masked := wU32 &&& 0xffc003e0
        if masked == 0x3dc003e0 || masked == 0x3d8003e0 then
          let isLdr := masked == 0x3dc003e0
          let vtIdx := (wU32 &&& 0x1f).toNat
          let immNat := (((wU32 >>> 10) &&& 0xfff).toNat) * 16
          let vtE := mkRawBv5 vtIdx
          let immE := mkRawBv64 immNat
          let addrMode := mkApp2 (mkConst ``Arm64.AddrMode.Offset) (mkConst ``Arm64.Reg.sp) immE
          let ie := mkApp3
            (mkConst (if isLdr then ``Arm64.Instr.ldrSimd else ``Arm64.Instr.strSimd))
            (mkConst ``Arm64.SimdMemSize.Q128) vtE addrMode
          let hDec ← mkFastDecodeProof wU32 wLit ie
          let hspEq ← mkExpectedTypeHint (← mkEqRefl spExpr)
            (← mkEq (mkApp (mkConst ``MachineRegs.sp) rbC) spExpr)
          let targetAddr := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst spExpr immE
          if isLdr then
            let some (val128, hHas) := findHasU128? spExpr targetAddr immNat mTree
              | throwError "sym_inv_fast: ldr slot sp+{immNat} not found at +{curOff}"
            let rbNext := Ntt1024Step.mkRbVHelper f34 sv32 vtIdx val128
            let hrb' ← mkExpectedTypeHint (← mkEqRefl rbNext)
              (← mkEq (mkApp3 (mkConst ``MachineRegs.writeVReg128) rbC vtE val128) rbNext)
            let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
              (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) rTail)
            let nextMVar ← mkFreshExprSyntheticOpaqueMVar
              (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre post) (← curGoal.getTag)
            curGoal.assign (mkAppN (mkConst ``step_inv_ldr128_sp)
              #[onExit, mTree, rFrame, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                vtE, spExpr, immE, val128, rbC, rbNext, post,
                hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
                hw, hDec, hspEq, hsp16Prf, hrb', hHas, nextMVar])
            return (false, nextMVar.mvarId!)
          else
            let newVal := sv32[vtIdx]!
            let hVal ← mkExpectedTypeHint (← mkEqRefl newVal)
              (← mkEq (mkApp2 (mkConst ``MachineRegs.readVReg128) rbC vtE) newVal)
            let some (mNext, hSet) := findSetU128? spExpr targetAddr newVal immNat mTree
              | throwError "sym_inv_fast: str slot sp+{immNat} not found at +{curOff}"
            let nextTail := mkApp2 (mkConst ``AtomSep.sepConj) mNext rFrame
            let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
              (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbC) nextTail)
            let nextMVar ← mkFreshExprSyntheticOpaqueMVar
              (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre post) (← curGoal.getTag)
            curGoal.assign (mkAppN (mkConst ``step_inv_str128_sp)
              #[onExit, mTree, mNext, rFrame, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
                vtE, spExpr, immE, newVal, rbC, post,
                hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
                hw, hDec, hspEq, hsp16Prf, hVal, hSet, nextMVar])
            return (false, nextMVar.mvarId!)
        -- Fast path 2: pure SIMD or GPR instruction
        Ntt1024InvSlice.ensureDecodeCached decCacheRef wU32
        let some (some (instExpr, _)) := (← decCacheRef.get)[wU32]?
          | throwError "sym_inv_fast: decode failed for word {wU32} at +{curOff}"
        let hDecLit ← mkFastDecodeProof wU32 wLit instExpr
        let pcCanon := mkApp6 (mkConst ``HAdd.hAdd [0, 0, 0]) bv64Ty bv64Ty bv64Ty addInst baseExpr (mkRawBv64 curOff)
        let pureRes? ← match ← Ntt1024Step.evalFastKyberPure? pcCanon instExpr rbC f34 sv32 with
          | some r => pure (some r)
          | none => evalFastGprPure? pcCanon instExpr rbC f34 sv32
        let some (rbNext, hEval) := pureRes?
          | throwError "sym_inv_fast: unhandled pure instruction `{instExpr}` at +{curOff}"
        let nextPre := mkApp2 (mkConst ``AtomSep.sepConj) ctxExpr
          (mkApp2 (mkConst ``AtomSep.sepConj) (mkApp (mkConst ``regsOwn) rbNext) rTail)
        let nextMVar ← mkFreshExprSyntheticOpaqueMVar
          (mkApp4 (mkConst ``Reaches) onExit nextPc nextPre post) (← curGoal.getTag)
        curGoal.assign (mkAppN (mkConst ``Ntt1024Base.step_seg_pure)
          #[onExit, rTail, atomConst, plExpr, segLenExpr, offLit, off4Lit, wLit,
            instExpr, rbC, rbNext, post, hlenPrf, hnorelPrf, halPrf, hoffAl, hoffBnd, hoff4,
            hw, hDecLit, hEval, nextMVar])
        return (false, nextMVar.mvarId!)
      if done then break
      curGoal := nextGoal
      stepsDone := stepsDone + 1
      if stepsDone % 32 == 0 then
        curGoal ← Ntt1024Step.latchSegRegsAndFpsr curGoal
    curGoal ← Ntt1024Step.latchSegRegsAndFpsr curGoal
    return curGoal
  replaceMainGoal [gFin]

end FastInvMeta

private def encVAllAtom : AtomSep.ObjLink.CodeAtom :=
  subAtom 4200 (lit_slice_bytes% kyberEncapsNeonAtom 0x9118 0x1860)
private theorem encVAllAtom_len : encVAllAtom.bytes.length = 0x1860 := by decide +kernel
private theorem encVAllAtom_norel : encVAllAtom.relocs = [] := rfl
private theorem encVAllAtom_align : Nat.max encVAllAtom.align 4 % 4 = 0 := rfl

set_option maxHeartbeats 1600000 in
/-- Full 1560-instruction unrolled `InvNTT` (`len = 8..128 + Barrett`) specification
    at `kyberEncapsNeonAtom +0x9118..+0xa978` on arbitrary `s0 : Vec32`. -/
theorem encVUnrolledVec32_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (s0 : Vec32) (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', EncVUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x78e0#64 →
      rb'.x1 = rb.sp + 0x68c0#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x78e0#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xa978#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          vec32Slots (rb.sp + 0x68c0#64) .full (invUnrolledVec32 s0) ∗
          ptsToU128 (rb.sp + 0x940#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x950 16 4 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9a0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9118#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        vec32Slots (rb.sp + 0x68c0#64) .full s0 ∗
        uninitSlots rb.sp 0x940 16 7 ∗ R) post := by
  generalize hs1 : stage8Vec32 s0 = s1
  generalize hs2 : stage16Vec32 s1 = s2
  generalize hs3 : stage32Vec32 s2 = s3
  generalize hs4 : stage64Vec32 s3 = s4
  generalize hs5 : stage128Vec32 s4 = s5
  generalize hs6 : barrettVec32 s5 = s6
  have hs6_eq : invUnrolledVec32 s0 = s6 := by
    dsimp only [invUnrolledVec32, Ntt1024InvUnrolledSpec.invUnrolledPartAVec32, Ntt1024InvUnrolledSpec.invUnrolledPartBVec32]; rw [hs1, hs2, hs3, hs4, hs5, hs6]
  dsimp only [vec32Slots, uninitSlots]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, AtomSep.sepConj_emp]
  mlkem_inv_unpack_rb rb
  refine reaches_cps_subslice_inline kyberEncapsNeonAtom_bytes_len (sub := encVAllAtom)
    (start := 0x9118) (len := 0x1860) (endOff := 0xa978)
    rfl (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (fun _plAll _hbackAll => ?_)
  mlkem_bal_mem
  sym_inv_fast encVAllAtom encVAllAtom_len encVAllAtom_norel encVAllAtom_align hsp to 0x40c
  mlkem_gen_dead [x0, x1, x2, x19, v7, v10, v12, v14, v30, v31]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast encVAllAtom encVAllAtom_len encVAllAtom_norel encVAllAtom_align hsp to 0x7ec
  mlkem_gen_dead [x1, x2, x19, v5, v9, v11, v12, v14, v27, v31]
  simp_inv_auto
  sym_inv_fast encVAllAtom encVAllAtom_len encVAllAtom_norel encVAllAtom_align hsp to 0xb84
  mlkem_gen_dead [v1, v8, v10, v13, v14, v26, v30]
  simp_inv_auto
  sym_inv_fast encVAllAtom encVAllAtom_len encVAllAtom_norel encVAllAtom_align hsp to 0x1020
  mlkem_gen_dead [v4, v5, v8, v9, v10, v11, v12, v13, v14, v17, v20, v28]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast encVAllAtom encVAllAtom_len encVAllAtom_norel encVAllAtom_align hsp to 0x142c
  mlkem_gen_dead [v5, v8, v9, v10, v11, v12, v13, v14, v26, v27, v28]
  simp_inv_auto
  mlkem_clear_inv_lets
  sym_inv_fast encVAllAtom encVAllAtom_len encVAllAtom_norel encVAllAtom_align hsp to 0x1860
  mlkem_gen_dead [x8, x9, allV]
  simp_inv_auto
  mlkem_clear_inv_lets
  mlkem_exit_cps _hbackAll _plAll
  refine reaches_bupd_body ?_ (hnext _ (by simp [EncVUnrolledRegsPreserved]) rfl rfl rfl rfl)
  rw [hs6_eq]
  dsimp only [vec32Slots, uninitSlots]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd, AtomSep.sepConj_emp]
  mlkem_bupd_perm

/-- `Poly16` bridge for `kyberEncapsNeonAtom +0x9118..+0xa978` taking the
    `len = 2, 4` output polynomial and producing `neonInvNttMontgomery16 dot`. -/
theorem encVUnrolled_spec
    (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dot : Poly16) (hdot : dot.size = 256)
    (rb : MachineRegs) (R : SepProp) (post : BitVec 64 → SepProp)
    (hsp : rb.sp.toNat % 16 = 0)
    (hnext : ∀ rb', EncVUnrolledRegsPreserved rb rb' →
      rb'.x0 = rb.sp + 0x78e0#64 →
      rb'.x1 = rb.sp + 0x68c0#64 →
      rb'.x2 = 0x200#64 →
      rb'.x19 = rb.sp + 0x78e0#64 →
      Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0xa978#64)
        (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb' ∗
          polyVecSlots (rb.sp + 0x68c0#64) .full (neonInvNttMontgomery16 dot) ∗
          ptsToU128 (rb.sp + 0x940#64) .full (dup8x16 20159#16) ∗ uninitSlots rb.sp 0x950 16 4 ∗ ptsToU128 (rb.sp + 0x990#64) .full (dup8x16 3329#16) ∗ ptsToUninit (rb.sp + 0x9a0#64) 16 ∗ R) post) :
    Reaches onExit (pl.atomAddr kyberEncapsNeonAtom.id + 0x9118#64)
      (CodeAtomLoaded kyberEncapsNeonAtom pl ∗ regsOwn rb ∗
        polyVecSlots (rb.sp + 0x68c0#64) .full
          (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1 ∗
        uninitSlots rb.sp 0x940 16 7 ∗ R) post := by
  rw [polyVecSlots_eq_vec32Slots (rb.sp + 0x68c0#64) .full]
  refine encVUnrolledVec32_spec onExit pl (Vec32.ofPoly (neonInvNttStage16 4 63 false (neonInvNttStage16 2 127 true dot).1).1) rb R post hsp
    (fun rb' hpres hx6_0 hx6_1 hx6_2 hx6_19  => ?_)
  rw [invUnrolledVec32_ofPoly_eq hdot, ← polyVecSlots_eq_vec32Slots (rb.sp + 0x68c0#64) .full]
  exact hnext rb' hpres hx6_0 hx6_1 hx6_2 hx6_19

end LibsignalBinary.Proofs.Crypto.MlKem.Ntt1024InvV0
