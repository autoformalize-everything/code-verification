/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.PqDynSites
import Computational.Proofs.ReductionDsl.AtomicSizeHonest
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach
import Computational.Proofs.WordRAM.Compile.MacroWord.OpExtraComb
import Computational.Proofs.WordRAM.DslWordCodecProofs
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Concrete Hooks for the `Auth.msgk` `dynX` Evaluator (`AuthMkSimDynXHooks`)

Untrusted, proof-side only (`std3` axioms only). Continuation of `AuthMkSimDynXSound`: the concrete
operator hook `auMkOpH` (`(pqAuthEMF w).opX`) with soundness `auMkOpH_ok` (`64 ≤ w`), and the
compute hooks `auMkRawCH` with soundness `auMkRawCH_ok` (`6 ≤ w ≤ 192`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks

open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXEval (BLin BLin.add BLin.c BLin.eval
  BLin.kq BLin.le BLin.max BLin.mk BShp BShp.bot BShp.join BShp.le BShpOK CompHooks CompHooks.mk
  CompHooks.qOut CompHooks.sOut FuelPoly FuelPoly.add FuelPoly.c FuelPoly.const FuelPoly.eval
  FuelPoly.kDh FuelPoly.kDh2 FuelPoly.kH FuelPoly.kHL FuelPoly.kL FuelPoly.kOn FuelPoly.kOn2
  FuelPoly.kRo FuelPoly.max FuelPoly.mk FuelPoly.mulTag FuelPoly.smul FuelPoly.zero LoopCapTag.const
  OpHook auMkRawTightSiteD baseOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXSound (BLin.eval_max_left
  BLin.eval_max_right BLin.eval_of_le BShp.join_ok_left BShp.join_ok_right BShp.le_ok CompHooksOK
  FuelPoly.eval_add FuelPoly.eval_le_max_left FuelPoly.eval_le_max_right FuelPoly.eval_mono
  FuelPoly.eval_zero FuelPoly.max_eval_le FuelPoly.mulTag_sound OpHookOK)

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Iface Ty pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh.Costed (pqPrfMkIface)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthMFOpB)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqPrfMkAnsBridge)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (authAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auPrfMkCapG)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)

variable {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}

/-! ## §6. Concrete operator hook `auMkOpH` (`(pqAuthEMF w).opX`) -/

section OpHookDefs

/-- Pick one of two linear bounds (smaller slope, then smaller constant); bounds `min x y`. -/
@[expose] def BLin.pick (a b : BLin) : BLin :=
  if a.kq < b.kq then a else if b.kq < a.kq then b else if a.c ≤ b.c then a else b

/-- Fuel polynomial `c + kL * L`. -/
@[expose] def FuelPoly.lin (c kL : ℕ) : FuelPoly := ⟨c, 0, 0, 0, 0, 0, 0, kL, 0, 0, 0⟩

/-- Linear cap on `AtomicSort.io` from a byte-length shape (`none` for non-flat sorts). -/
@[expose] def baseIoCap : (b : AtomicSort) → BLin → Option BLin
  | .pbytes _, s | .bytes _, s => some ⟨(s.c + 31) / 32 + 1, (s.kq + 31) / 32⟩
  | .pu32, _ | .u8, _ | .u32, _ | .u64, _ | .bv128, _ | .bv256, _ => some ⟨1, 0⟩
  | .bv512, _ => some ⟨2, 0⟩
  | .fin n, _ => some ⟨n + 1, 0⟩
  | _, _ => none

/-- Linear cap on `Ty.io` from a value shape (`none` on lists / tables / unbounded naturals). -/
@[expose] def ioCapS : (t : Ty pqAtomicSig) → BShp t → Option BLin
  | .base b, s => baseIoCap b s
  | .unit, _ | .bool, _ => some ⟨1, 0⟩
  | .nat, s => s.map fun b => ⟨(b.c + 256) / 256 + 1, (b.kq + 255) / 256⟩
  | .opt t, s => (ioCapS t s).map fun b => ⟨b.c + 1, b.kq⟩
  | .prod t u, s =>
    match ioCapS t s.1, ioCapS u s.2 with
    | some a, some b => some ⟨1 + a.c + b.c, a.kq + b.kq⟩
    | _, _ => none
  | .sum t u, s =>
    match ioCapS t s.1, ioCapS u s.2 with
    | some a, some b => some ⟨1 + Nat.max a.c b.c, Nat.max a.kq b.kq⟩
    | _, _ => none
  | .list _, _ | .tbl _, _ => none

/-- Output shape of an operator (`none` outside the flat byte / word fragment). -/
@[expose] def auMkOutShp : (o : AtomicPureOp) → BShp (pqAtomicOps.dom o) →
    Option (BShp (pqAtomicOps.cod o))
  | .pbytesLit _ v, _ => some (⟨v.length, 0⟩ : BLin)
  | .bytesLit _ v, _ => some (⟨v.length, 0⟩ : BLin)
  | .pbytesCat _ _, s => some (BLin.add s.1 s.2)
  | .bytesCat _ _, s => some (BLin.add s.1 s.2)
  | .bytesAppend8, s => some (⟨s.1.c + 8, s.1.kq⟩ : BLin)
  | .bytesAppend16, s => some (⟨s.1.c + 16, s.1.kq⟩ : BLin)
  | .pbytesCons _ _, s => some (⟨s.c + 1, s.kq⟩ : BLin)
  | .bytesCons _ _, s => some (⟨s.c + 1, s.kq⟩ : BLin)
  | .pbytesWiden _ _, s => some s
  | .bytesWiden _ _, s => some s
  | .pbytesToBytes _, s => some s
  | .bytesToPbytes _, s => some s
  | .pbytesTakeK _ k, _ => some (⟨(k : ℕ), 0⟩ : BLin)
  | .bytesTakeK _ k, _ => some (⟨(k : ℕ), 0⟩ : BLin)
  | .pbytesTake _, s => some s.2
  | .bytesTake _, s => some s.2
  | .pbytesDrop _, s => some s.2
  | .bytesDrop _, s => some s.2
  | .pbytesLen _, s => some (some s)
  | .bytesLen _, s => some (some s)
  | .pbVarint, s => s.map fun b => (⟨b.c + 2, b.kq⟩ : BLin)
  | .bv256ToPbytes32, _ => some (⟨32, 0⟩ : BLin)
  | .bv256ToBytes32, _ => some (⟨32, 0⟩ : BLin)
  | .u32BeBytes, _ => some (⟨4, 0⟩ : BLin)
  | .u64LeBytes, _ => some (⟨8, 0⟩ : BLin)
  | .bv128ToBytes16, _ => some (⟨16, 0⟩ : BLin)
  | .bv512ToBytes64, _ => some (⟨64, 0⟩ : BLin)
  | .bv512ToPbytes64, _ => some (⟨64, 0⟩ : BLin)
  | .u8ToNat, _ => some (some ⟨255, 0⟩)
  | .pu32ToNat, _ => some (some ⟨4294967295, 0⟩)
  | .u32ToNat, _ => some (some ⟨4294967295, 0⟩)
  | .u64ToNat, _ => some (some ⟨18446744073709551615, 0⟩)
  | .finVal n, _ => some (some ⟨n, 0⟩)
  | .pbytesEq _ _, _ | .bytesEq _ _, _ | .bytesLtOp _ _, _ | .finEq _, _
  | .checkShortCiphertext, _ | .pu32Eq, _ | .u8Eq, _ | .u8Lt, _ | .u32Eq, _ | .u32Lt, _
  | .u64Eq, _ | .u64Lt, _ | .bv128Eq, _ | .bv256Eq, _ => some ()
  | .pu32Lit _, _ | .pu32OfNat, _ | .u32ToPu32, _ | .u8Lit _, _ | .u8OfNat, _ | .u64Trunc8, _
  | .u32Lit _, _ | .u32OfNat, _ | .pu32ToU32, _ | .u32Add, _ | .u32Sub, _
  | .u64Lit _, _ | .u64OfNat, _ | .u64Add, _ | .u64Sub, _ | .bytesToU64Le, _
  | .bv128Lit _, _ | .bv128Xor, _ | .bytesToBv128, _
  | .bv256Lit _, _ | .pbytesToBv256, _ | .bytesToBv256, _ | .bv512Lit _, _ => some (⟨0, 0⟩ : BLin)
  | _, _ => none

/-- Generic charge `1377 · cost + 1377 · (io(dom) + io(cod))` from the shapes. -/
@[expose] def genFuel (o : AtomicPureOp) (s : BShp (pqAtomicOps.dom o))
    (s' : BShp (pqAtomicOps.cod o)) : Option FuelPoly :=
  match ioCapS _ s, ioCapS _ s' with
  | some a, some b =>
    some (FuelPoly.lin (1377 * pqAtomicOps.cost o + 1377 * (a.c + b.c)) (1377 * (a.kq + b.kq)))
  | _, _ => none

/-- Length-first blob-equality charge on the picked (shorter) operand bound (`w ≥ 64`). -/
@[expose] def eqFuel (p : BLin) : FuelPoly := FuelPoly.lin (139 * (p.c / 64 + 2)) (3 * p.kq)

/-- Byte-string `<` charge `63 · min + 86` on the picked operand bound (exact `pqEMF` opX bound). -/
@[expose] def ltFuel (p : BLin) : FuelPoly := FuelPoly.lin (63 * p.c + 86) (63 * p.kq)

/-- Operator charge: min-based for `bytesEq` / `pbytesEq` / `bytesLtOp`, exact `pqEMF` charges for the
`pbytes*` slice ops, generic otherwise. -/
@[expose] def auMkOpFuel : (o : AtomicPureOp) → BShp (pqAtomicOps.dom o) →
    BShp (pqAtomicOps.cod o) → Option FuelPoly
  | .bytesEq _ _, s, _ => some (eqFuel (BLin.pick s.1 s.2))
  | .pbytesEq _ _, s, _ => some (eqFuel (BLin.pick s.1 s.2))
  | .bytesLtOp _ _, s, _ => some (ltFuel (BLin.pick s.1 s.2))
  | .pbytesWiden _ _, _, _ => some (FuelPoly.const 6)
  | .pbytesToBytes _, _, _ => some (FuelPoly.const 6)
  | .pbytesLen _, _, _ => some (FuelPoly.const 13)
  | .pu32OfNat, _, _ => some (FuelPoly.const 16)
  | .bv256ToPbytes32, _, _ => some (FuelPoly.const 1436)
  | .pbytesTakeK _ _, s, _ => some (FuelPoly.lin (38 * s.c + 66) (38 * s.kq))
  | .pbytesDrop _, s, _ => some (FuelPoly.lin (38 * s.2.c + 66) (38 * s.2.kq))
  | .pbytesCons _ _, s, _ => some (FuelPoly.lin (38 * s.c + 66) (38 * s.kq))
  | .pbytesCat _ _, s, _ => some (FuelPoly.lin (38 * (s.1.c + s.2.c) + 66) (38 * (s.1.kq + s.2.kq)))
  | o, s, s' => genFuel o s s'

/-- **Concrete operator hook** for `(pqAuthEMF w).opX` (`w ≥ 64`): `none` outside `pqAuthMFOpB`. -/
@[expose] def auMkOpH : OpHook := fun o s =>
  if pqAuthMFOpB o then
    match auMkOutShp o s with
    | some s' =>
      match auMkOpFuel o s s' with
      | some f => some (f, s')
      | none => none
    | none => none
  else none

end OpHookDefs

open Computational.Proofs.WordRAM.Native.Layout (Lay layEnc)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Form1.Pqxdh.AuthGapDhReach (sEnc_pbytes_len sEnc_bytes_len)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqPrfMkQuerySer flatSer authPTagDomSer ptagIdx
  ptagIdx_encode_len_le fmTagIdx fmTagIdx_encode_len_le regQ_ge_13 ptagDom_flat fmTagDom_flat)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat)

/-! ## §7. Compute hooks `auMkRawCH` (samplers `6`, queries `auMkRawBitsQ`) -/

section CompHookDefs

/-- Every byte leaf `≤ c`; naturals unbounded. -/
@[expose] def capShp (c : ℕ) : (t : Ty pqAtomicSig) → BShp t
  | .base _ => (⟨c, 0⟩ : BLin)
  | .nat => none
  | .prod t u | .sum t u => (capShp c t, capShp c u)
  | .opt t | .list t | .tbl t => capShp c t
  | .unit | .bool => ()

/-- Flat layouts (no lists / tag chains). -/
@[expose] def layFlat : {t : Ty pqAtomicSig} → Lay (S := pqAtomicSig) t → Bool
  | _, .unit | _, .bool | _, .nat | _, .natFix _ | _, .base _ _ => true
  | _, .opt L => layFlat L
  | _, .sum L M | _, .prod L M => layFlat L && layFlat M
  | _, .list _ | _, .tag _ => false

/-- Cap on the structural bit length `(flatSer …).bits x` (byte leaves `9·len + 1`,
one tag bit per `opt` / `sum`; `none` off the flat byte fragment). -/
@[expose] def bcapS : (t : Ty pqAtomicSig) → BShp t → Option BLin
  | .base (.pbytes _), s | .base (.bytes _), s => some ⟨9 * s.c + 1, 9 * s.kq⟩
  | .unit, _ => some ⟨0, 0⟩
  | .bool, _ => some ⟨1, 0⟩
  | .opt t, s => (bcapS t s).map fun b => ⟨b.c + 1, b.kq⟩
  | .prod t u, s =>
    match bcapS t s.1, bcapS u s.2 with
    | some a, some b => some (BLin.add a b)
    | _, _ => none
  | .sum t u, s =>
    match bcapS t s.1, bcapS u s.2 with
    | some a, some b => some ⟨1 + Nat.max a.c b.c, Nat.max a.kq b.kq⟩
    | _, _ => none
  | _, _ => none

end CompHookDefs

section CompHookSound

theorem capShp_ok (L c : ℕ) : ∀ {t : Ty pqAtomicSig} (lay : Lay (S := pqAtomicSig) t) (v : t.denote),
    layFlat lay = true → (layEnc sEnc lay v).length ≤ c → BShpOK L t (capShp (c / 9) t) v
  | _, .unit, _, _, _ | _, .bool, _, _, _ => trivial
  | _, .nat, _, _, _ | _, .natFix _, _, _, _ => trivial
  | _, .base b _, v, _, h => by
      simp only [layEnc] at h
      cases b with
      | pbytes m => rw [sEnc_pbytes_len] at h; show v.length ≤ c / 9 + 0 * L; omega
      | bytes m => rw [sEnc_bytes_len] at h; show v.length ≤ c / 9 + 0 * L; omega
      | _ => trivial
  | _, .opt L', v, hf, h => fun a ha => by
      subst ha
      simp only [layEnc, List.length_cons] at h
      exact capShp_ok L c L' a hf (by omega)
  | _, .sum L1 L2, v, hf, h => by
      simp only [layFlat, Bool.and_eq_true] at hf
      refine ⟨fun a ha => ?_, fun b hb => ?_⟩
      · subst ha; simp only [layEnc, List.length_cons] at h
        exact capShp_ok L c L1 a hf.1 (by omega)
      · subst hb; simp only [layEnc, List.length_cons] at h
        exact capShp_ok L c L2 b hf.2 (by omega)
  | _, .prod L1 L2, v, hf, h => by
      simp only [layFlat, Bool.and_eq_true] at hf
      simp only [layEnc, List.length_append] at h
      exact ⟨capShp_ok L c L1 v.1 hf.1 (by omega), capShp_ok L c L2 v.2 hf.2 (by omega)⟩
  | _, .list _, _, hf, _ | _, .tag _, _, hf, _ => absurd hf (by simp [layFlat])

theorem flatBits_le {w : ℕ} {lenR : Fin Computational.Proofs.WordRAM.Compile.Interface.numRegs} (h13 : 13 ≤ lenR.val) (L : ℕ) :
    ∀ (t : Ty pqAtomicSig) (h : tyFlat t) (π : List Bool) (s : BShp t) (b : BLin) (x : t.denote),
      bcapS t s = some b → BShpOK L t s x →
        ((flatSer (w := w) h13 t h π).bits x).length ≤ b.eval L
  | .base (.pbytes m), _, _, s, b, x, hb, hx => by
      simp only [bcapS, Option.some.injEq] at hb; subst hb
      show (sEnc (S := pqAtomicSig) (.pbytes m) x).length ≤ _
      rw [sEnc_pbytes_len]
      have hx' : x.length ≤ s.c + s.kq * L := hx
      have e : 9 * s.kq * L = 9 * (s.kq * L) := Nat.mul_assoc _ _ _
      simp only [BLin.eval]; rw [e]; omega
  | .base (.bytes m), _, _, s, b, x, hb, hx => by
      simp only [bcapS, Option.some.injEq] at hb; subst hb
      show (sEnc (S := pqAtomicSig) (.bytes m) x).length ≤ _
      rw [sEnc_bytes_len]
      have hx' : x.length ≤ s.c + s.kq * L := hx
      have e : 9 * s.kq * L = 9 * (s.kq * L) := Nat.mul_assoc _ _ _
      simp only [BLin.eval]; rw [e]; omega
  | .unit, _, _, _, b, _, hb, _ => by
      simp only [bcapS, Option.some.injEq] at hb; subst hb
      show ([] : List Bool).length ≤ _; simp
  | .bool, _, _, _, b, x, hb, _ => by
      simp only [bcapS, Option.some.injEq] at hb; subst hb
      show [x].length ≤ _; simp [BLin.eval]
  | .opt t, h, π, s, b, x, hb, hx => by
      simp only [bcapS, Option.map_eq_some_iff] at hb
      obtain ⟨a, ha, rfl⟩ := hb
      cases x with
      | none => show [false].length ≤ _; simp only [List.length_singleton, BLin.eval]; omega
      | some v =>
        have ih := flatBits_le (w := w) h13 L t h (π ++ [false]) s a v ha (hx v rfl)
        show (true :: (flatSer (w := w) h13 t h (π ++ [false])).bits v).length ≤ _
        simp only [List.length_cons, BLin.eval] at ih ⊢
        omega
  | .prod t u, h, π, s, b, x, hb, hx => by
      simp only [bcapS] at hb
      split at hb
      · rename_i a1 a2 h1 h2
        simp only [Option.some.injEq] at hb; subst hb
        have ih1 := flatBits_le (w := w) h13 L t h.1 (π ++ [false]) s.1 a1 x.1 h1 hx.1
        have ih2 := flatBits_le (w := w) h13 L u h.2 (π ++ [true]) s.2 a2 x.2 h2 hx.2
        show ((flatSer (w := w) h13 t h.1 (π ++ [false])).bits x.1 ++
          (flatSer (w := w) h13 u h.2 (π ++ [true])).bits x.2).length ≤ _
        simp only [List.length_append, BLin.eval, BLin.add, Nat.add_mul] at ih1 ih2 ⊢
        omega
      · exact absurd hb (by simp)
  | .sum t u, h, π, s, b, x, hb, hx => by
      simp only [bcapS] at hb
      split at hb
      · rename_i a1 a2 h1 h2
        simp only [Option.some.injEq] at hb; subst hb
        cases x with
        | inl v =>
          have ih := flatBits_le (w := w) h13 L t h.1 (π ++ [true]) s.1 a1 v h1 (hx.1 v rfl)
          have hm : a1.c + a1.kq * L ≤ Nat.max a1.c a2.c + Nat.max a1.kq a2.kq * L :=
            Nat.add_le_add (Nat.le_max_left _ _) (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
          show (false :: (flatSer (w := w) h13 t h.1 (π ++ [true])).bits v).length ≤ _
          simp only [List.length_cons, BLin.eval] at ih hm ⊢
          omega
        | inr v =>
          have ih := flatBits_le (w := w) h13 L u h.2 (π ++ [true]) s.2 a2 v h2 (hx.2 v rfl)
          have hm : a2.c + a2.kq * L ≤ Nat.max a1.c a2.c + Nat.max a1.kq a2.kq * L :=
            Nat.add_le_add (Nat.le_max_right _ _) (Nat.mul_le_mul_right _ (Nat.le_max_right _ _))
          show (true :: (flatSer (w := w) h13 u h.2 (π ++ [true])).bits v).length ≤ _
          simp only [List.length_cons, BLin.eval] at ih hm ⊢
          omega
      · exact absurd hb (by simp)
  | .nat, _, _, _, _, _, hb, _ | .list _, _, _, _, _, _, hb, _ | .tbl _, _, _, _, _, _, hb, _ => by
      simp [bcapS] at hb
  | .base (.fin _), _, _, _, _, _, hb, _ | .base .pu32, _, _, _, _, _, hb, _
  | .base .u8, _, _, _, _, _, hb, _ | .base .u32, _, _, _, _, _, hb, _
  | .base .u64, _, _, _, _, _, hb, _ | .base .bv128, _, _, _, _, _, hb, _
  | .base .bv256, _, _, _, _, _, hb, _ | .base .bv512, _, _, _, _, _, hb, _
  | .base .pk, _, _, _, _, _, hb, _ | .base .idKey, _, _, _, _, _, hb, _
  | .base .plain, _, _, _, _, _, hb, _ | .base .pt, _, _, _, _, _, hb, _
  | .base .ghostSt, _, _, _, _, _, hb, _ | .base .binSt, _, _, _, _, _, hb, _ => by
      simp [bcapS] at hb

theorem sampleIndex_le (N : ℕ) : ∀ y ∈ support (ReductionDsl.sampleIndex N), y ≤ N := by
  intro y hy
  unfold ReductionDsl.sampleIndex at hy
  split at hy
  · simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hy
    obtain ⟨a, _, rfl⟩ := hy
    exact Nat.le_of_lt a.isLt
  · simp only [support_pure, Set.mem_singleton_iff] at hy; omega

end CompHookSound

open _root_.ReductionDsl (bits)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF_opTableOKSize_opB)
open Computational.Proofs.ReductionDsl.AtomicSizeHonest (pbVarint_length_le_bits)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (pqEMF_opX_bytesLtOp_le
  pqEMF_opX_bytesEq_le pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesWiden pqEMF_opX_pbytesToBytes
  pqEMF_opX_pbytesLen pqEMF_opX_pu32OfNat pqEMF_opX_bv256ToPbytes32 pqEMF_opX_pbytesTakeK
  pqEMF_opX_pbytesDrop pqEMF_opX_pbytesCons pqEMF_opX_pbytesCat)

/-! ## §8. Operator hook soundness `auMkOpH_ok` -/

section OpHookSound

/-- `⌊(a + k·L)/d⌋ ≤ ⌊a/d⌋ + ⌈k/d⌉·L`. -/
theorem div_lin_le (a k L d : ℕ) (hd : 0 < d) : (a + k * L) / d ≤ a / d + ((k + d - 1) / d) * L := by
  have hk : k ≤ d * ((k + d - 1) / d) := by
    have h1 := Nat.div_add_mod (k + d - 1) d
    have h2 := Nat.mod_lt (k + d - 1) hd
    omega
  have h3 : k * L ≤ d * ((k + d - 1) / d * L) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right L hk
  calc (a + k * L) / d ≤ (a + d * ((k + d - 1) / d * L)) / d :=
        Nat.div_le_div_right (Nat.add_le_add_left h3 a)
    _ = a / d + (k + d - 1) / d * L := Nat.add_mul_div_left _ _ hd

theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; omega

theorem bits_div_le (n : ℕ) : bits n / 256 ≤ n := by
  have := bits_le_succ n; omega

/-- Byte-length → word-I/O cap. -/
theorem io_bytes_le (len : ℕ) (s : BLin) (L : ℕ) (h : len ≤ s.eval L) :
    (len + 31) / 32 + 1 ≤ (⟨(s.c + 31) / 32 + 1, (s.kq + 31) / 32⟩ : BLin).eval L := by
  have h1 : (len + 31) / 32 ≤ (s.c + 31 + s.kq * L) / 32 :=
    Nat.div_le_div_right (by unfold BLin.eval at h; omega)
  have h2 := div_lin_le (s.c + 31) s.kq L 32 (by omega)
  simp only [BLin.eval] at h2 ⊢
  have e : s.kq + 32 - 1 = s.kq + 31 := by omega
  rw [e] at h2
  omega

theorem baseIoCap_ok (L : ℕ) : ∀ (b : AtomicSort) (s c : BLin) (x : pqAtomicSig.den b),
    baseIoCap b s = some c → baseOK L b s x → pqAtomicSig.io b x ≤ c.eval L := by
  intro b s c x hc hx
  cases b <;> simp only [baseIoCap, Option.some.injEq, reduceCtorEq] at hc <;> subst hc
  case pbytes => exact io_bytes_le _ s L hx
  case bytes => exact io_bytes_le _ s L hx
  case fin n =>
    show bits x.val / 256 + 1 ≤ n + 1 + 0 * L
    have := bits_div_le x.val; have := x.isLt; omega
  all_goals simp [BLin.eval, _root_.ReductionDsl.AtomicSort.io]

theorem ioCapS_ok (L : ℕ) : ∀ (t : Ty pqAtomicSig) (s : BShp t) (c : BLin) (x : t.denote),
    ioCapS t s = some c → BShpOK L t s x → Ty.io t x ≤ c.eval L := by
  intro t
  induction t with
  | base b => intro s c x hc hx; exact baseIoCap_ok L b s c x hc hx
  | unit => intro s c x hc _; simp only [ioCapS, Option.some.injEq] at hc; subst hc
            simp [Ty.io, BLin.eval]
  | bool => intro s c x hc _; simp only [ioCapS, Option.some.injEq] at hc; subst hc
            simp [Ty.io, BLin.eval]
  | nat =>
    intro s c (x : ℕ) hc hx
    cases s with
    | none => simp [ioCapS] at hc
    | some b =>
      simp only [ioCapS, Option.map_some, Option.some.injEq] at hc; subst hc
      have hx' : x ≤ b.c + b.kq * L := hx
      have h0 := bits_le_succ x
      have h1 : bits x / 256 ≤ (b.c + 1 + b.kq * L) / 256 := Nat.div_le_div_right (by omega)
      have h2 := div_lin_le (b.c + 1) b.kq L 256 (by omega)
      have e : b.kq + 256 - 1 = b.kq + 255 := by omega
      rw [e] at h2
      have h3 : (b.c + 1) / 256 ≤ (b.c + 256) / 256 := Nat.div_le_div_right (by omega)
      show bits x / 256 + 1 ≤ (b.c + 256) / 256 + 1 + (b.kq + 255) / 256 * L
      omega
  | opt t iht =>
    intro s c x hc hx
    cases hct : ioCapS t s with
    | none => simp [ioCapS, hct] at hc
    | some a =>
      simp only [ioCapS, hct, Option.map_some, Option.some.injEq] at hc; subst hc
      cases x with
      | none => show 1 ≤ a.c + 1 + a.kq * L; omega
      | some v =>
        have := iht s a v hct (hx v rfl)
        simp only [Ty.io, BLin.eval] at this ⊢; omega
  | prod t u iht ihu =>
    intro s c x hc hx
    cases hct : ioCapS t s.1 with
    | none => simp [ioCapS, hct] at hc
    | some a =>
      cases hcu : ioCapS u s.2 with
      | none => simp [ioCapS, hct, hcu] at hc
      | some b =>
        simp only [ioCapS, hct, hcu, Option.some.injEq] at hc; subst hc
        have h1 := iht s.1 a x.1 hct hx.1
        have h2 := ihu s.2 b x.2 hcu hx.2
        simp only [Ty.io, BLin.eval, Nat.add_mul] at h1 h2 ⊢; omega
  | sum t u iht ihu =>
    intro s c x hc hx
    cases hct : ioCapS t s.1 with
    | none => simp [ioCapS, hct] at hc
    | some a =>
      cases hcu : ioCapS u s.2 with
      | none => simp [ioCapS, hct, hcu] at hc
      | some b =>
        simp only [ioCapS, hct, hcu, Option.some.injEq] at hc; subst hc
        have ha : a.kq * L ≤ Nat.max a.kq b.kq * L := Nat.mul_le_mul_right L (Nat.le_max_left _ _)
        have hb : b.kq * L ≤ Nat.max a.kq b.kq * L := Nat.mul_le_mul_right L (Nat.le_max_right _ _)
        have hac : a.c ≤ Nat.max a.c b.c := Nat.le_max_left _ _
        have hbc : b.c ≤ Nat.max a.c b.c := Nat.le_max_right _ _
        cases x with
        | inl v =>
          have h1 := iht s.1 a v hct (hx.1 v rfl)
          simp only [Ty.io, BLin.eval] at h1 ⊢; omega
        | inr v =>
          have h2 := ihu s.2 b v hcu (hx.2 v rfl)
          simp only [Ty.io, BLin.eval] at h2 ⊢; omega
  | list t _ => intro s c x hc _; simp [ioCapS] at hc
  | tbl t _ => intro s c x hc _; simp [ioCapS] at hc

/-- `pick` bounds the minimum. -/
theorem BLin.pick_ok (L : ℕ) {x y : ℕ} {p q : BLin} (hx : x ≤ p.eval L) (hy : y ≤ q.eval L) :
    min x y ≤ (BLin.pick p q).eval L := by
  unfold BLin.pick
  split_ifs
  · exact le_trans (Nat.min_le_left _ _) hx
  · exact le_trans (Nat.min_le_right _ _) hy
  · exact le_trans (Nat.min_le_left _ _) hx
  · exact le_trans (Nat.min_le_right _ _) hy

variable (F : AuthKindFuels) (M L : ℕ)

theorem genFuel_ok (o : AtomicPureOp) (s : BShp (pqAtomicOps.dom o)) (s' : BShp (pqAtomicOps.cod o))
    (f : FuelPoly) (hf : genFuel o s s' = some f) (x : (pqAtomicOps.dom o).denote)
    (hx : BShpOK L _ s x) (hx' : BShpOK L _ s' (pqAtomicOps.eval o x)) :
    1377 * pqAtomicOps.cost o + 1377 * pqAtomicOps.ioW o x ≤ f.eval F M L := by
  unfold genFuel at hf
  cases ha : ioCapS _ s with
  | none => simp [ha] at hf
  | some a =>
    cases hb : ioCapS _ s' with
    | none => simp [ha, hb] at hf
    | some b =>
      simp only [ha, hb, Option.some.injEq] at hf; subst hf
      have h1 := ioCapS_ok L _ s a x ha hx
      have h2 := ioCapS_ok L _ s' b _ hb hx'
      simp only [BLin.eval] at h1 h2
      simp only [_root_.ReductionDsl.Ops.ioW, FuelPoly.eval, FuelPoly.lin]
      have e : 1377 * (a.kq + b.kq) * L = 1377 * (a.kq * L) + 1377 * (b.kq * L) := by ring
      rw [e]; omega

theorem eqFuel_ok {w : ℕ} (hw : 64 ≤ w) (p : BLin) (m : ℕ) (hm : m ≤ p.eval L) :
    139 * (m / w + 1) ≤ (eqFuel p).eval F M L := by
  have h1 : m / w ≤ m / 64 := Nat.div_le_div_left hw (by omega)
  have h2 : m / 64 ≤ (p.c + p.kq * L) / 64 := Nat.div_le_div_right hm
  simp only [eqFuel, FuelPoly.eval, FuelPoly.lin]
  have e : 3 * p.kq * L = 3 * (p.kq * L) := by ring
  rw [e]
  generalize p.kq * L = Y at h2 ⊢
  omega

end OpHookSound

section OpHookSound2

theorem pbVarint_len_le (n c k L : ℕ) (h : n ≤ c + k * L) :
    (SignalPqxdh.pbVarint n).length ≤ (c + 2) + k * L := by
  have h2 := pbVarint_length_le_bits n
  have h3 := bits_le_succ n
  omega

variable (F : AuthKindFuels) (M L : ℕ)

/-- Output-shape soundness of `auMkOutShp`. -/
theorem auMkOutShp_ok (o : AtomicPureOp) (s : BShp (pqAtomicOps.dom o)) (s' : BShp (pqAtomicOps.cod o))
    (h : auMkOutShp o s = some s') (x : (pqAtomicOps.dom o).denote) (hx : BShpOK L _ s x) :
    BShpOK L _ s' (pqAtomicOps.eval o x) := by
  cases o <;> simp only [auMkOutShp, reduceCtorEq, Option.some.injEq] at h
  case pbytesLit _ v => subst h; show v.length ≤ v.length + 0 * L; omega
  case bytesLit _ v => subst h; show v.length ≤ v.length + 0 * L; omega
  case pbytesCat =>
    subst h; obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.c + s.1.kq * L := hx.1
    have h2 : b.length ≤ s.2.c + s.2.kq * L := hx.2
    show (a ++ b).length ≤ (s.1.c + s.2.c) + (s.1.kq + s.2.kq) * L
    rw [List.length_append, Nat.add_mul]; omega
  case bytesCat =>
    subst h; obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.c + s.1.kq * L := hx.1
    have h2 : b.length ≤ s.2.c + s.2.kq * L := hx.2
    show (a ++ b).length ≤ (s.1.c + s.2.c) + (s.1.kq + s.2.kq) * L
    rw [List.length_append, Nat.add_mul]; omega
  case bytesAppend8 =>
    subst h; obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.c + s.1.kq * L := hx.1
    have h2 := List.length_take_le 8 b
    show (a ++ b.take 8).length ≤ (s.1.c + 8) + s.1.kq * L
    rw [List.length_append]; omega
  case bytesAppend16 =>
    subst h; obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.c + s.1.kq * L := hx.1
    have h2 := List.length_take_le 16 b
    show (a ++ b.take 16).length ≤ (s.1.c + 16) + s.1.kq * L
    rw [List.length_append]; omega
  case pbytesCons b _ =>
    subst h
    have h1 : x.length ≤ s.c + s.kq * L := hx
    show (b :: x).length ≤ (s.c + 1) + s.kq * L
    rw [List.length_cons]; omega
  case bytesCons b _ =>
    subst h
    have h1 : x.length ≤ s.c + s.kq * L := hx
    show (b :: x).length ≤ (s.c + 1) + s.kq * L
    rw [List.length_cons]; omega
  case pbytesTakeK _ k =>
    subst h; have := List.length_take_le (k : ℕ) x
    show (x.take k).length ≤ (k : ℕ) + 0 * L; omega
  case bytesTakeK _ k =>
    subst h; have := List.length_take_le (k : ℕ) x
    show (x.take k).length ≤ (k : ℕ) + 0 * L; omega
  case pbytesTake =>
    subst h; obtain ⟨n, a⟩ := x
    have h1 : a.length ≤ s.2.c + s.2.kq * L := hx.2
    have := List.length_take_le' n a
    show (a.take n).length ≤ s.2.c + s.2.kq * L; omega
  case bytesTake =>
    subst h; obtain ⟨n, a⟩ := x
    have h1 : a.length ≤ s.2.c + s.2.kq * L := hx.2
    have := List.length_take_le' n a
    show (a.take n).length ≤ s.2.c + s.2.kq * L; omega
  case pbytesDrop =>
    subst h; obtain ⟨n, a⟩ := x
    have h1 : a.length ≤ s.2.c + s.2.kq * L := hx.2
    show (a.drop n).length ≤ s.2.c + s.2.kq * L; rw [List.length_drop]; omega
  case bytesDrop =>
    subst h; obtain ⟨n, a⟩ := x
    have h1 : a.length ≤ s.2.c + s.2.kq * L := hx.2
    show (a.drop n).length ≤ s.2.c + s.2.kq * L; rw [List.length_drop]; omega
  case pbytesLen => subst h; exact hx
  case bytesLen => subst h; exact hx
  case pbytesWiden => subst h; exact hx
  case bytesWiden => subst h; exact hx
  case pbVarint =>
    cases s with
    | none => simp at h
    | some b =>
      simp only [Option.map_some, Option.some.injEq] at h; subst h
      exact pbVarint_len_le x b.c b.kq L hx
  case pbytesToBytes =>
    subst h; have h1 : x.length ≤ s.eval L := hx
    show (CryptoVerification.E2E.ofU8 x).length ≤ s.eval L
    simpa [CryptoVerification.E2E.ofU8] using h1
  case bytesToPbytes =>
    subst h; have h1 : x.length ≤ s.eval L := hx
    show (CryptoVerification.E2E.toU8 x).length ≤ s.eval L
    simpa [CryptoVerification.E2E.toU8] using h1
  case bv256ToPbytes32 =>
    subst h; show (SignalPqxdh.word256ToBytes x).length ≤ 32 + 0 * L
    simp [SignalPqxdh.word256ToBytes]
  case bv256ToBytes32 =>
    subst h; show (CryptoGames.HMAC.keyToBytes32 x).length ≤ 32 + 0 * L
    simp [CryptoGames.HMAC.keyToBytes32]
  case u32BeBytes =>
    subst h; show (CryptoGames.HMAC.toBEBytes 4 x).length ≤ 4 + 0 * L
    simp [CryptoGames.HMAC.toBEBytes]
  case u64LeBytes =>
    subst h; show (_root_.ReductionDsl.toLEBytes 8 x).length ≤ 8 + 0 * L
    simp [_root_.ReductionDsl.toLEBytes]
  case bv128ToBytes16 =>
    subst h; show (_root_.ReductionDsl.toLEBytes 16 x).length ≤ 16 + 0 * L
    simp [_root_.ReductionDsl.toLEBytes]
  case bv512ToBytes64 =>
    subst h; show (CryptoVerification.LibsignalSpqrV1.coinBytes x).length ≤ 64 + 0 * L
    simp [CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case bv512ToPbytes64 =>
    subst h
    show (CryptoVerification.E2E.toU8 (CryptoVerification.LibsignalSpqrV1.coinBytes x)).length ≤
      64 + 0 * L
    simp [CryptoVerification.E2E.toU8, CryptoVerification.LibsignalSpqrV1.coinBytes_length]
  case u8ToNat =>
    subst h; have : x.toNat < 256 := x.isLt
    show x.toNat ≤ 255 + 0 * L; omega
  case pu32ToNat =>
    subst h; have : x.toNat < 4294967296 := x.toBitVec.isLt
    show x.toNat ≤ 4294967295 + 0 * L; omega
  case u32ToNat =>
    subst h; have : x.toNat < 4294967296 := x.isLt
    show x.toNat ≤ 4294967295 + 0 * L; omega
  case u64ToNat =>
    subst h; have : x.toNat < 18446744073709551616 := x.isLt
    show x.toNat ≤ 18446744073709551615 + 0 * L; omega
  case finVal n =>
    subst h; have := x.isLt
    show x.val ≤ n + 0 * L; omega
  all_goals exact True.intro

/-- Operator-charge soundness: `(pqAuthEMF w).opX ≤ auMkOpFuel` on `pqAuthMFOpB` (`64 ≤ w`). -/
theorem auMkOpFuel_ok {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp) (hB : pqAuthMFOpB o = true)
    (s : BShp (pqAtomicOps.dom o)) (s' : BShp (pqAtomicOps.cod o)) (f : FuelPoly)
    (hf : auMkOpFuel o s s' = some f) (x : (pqAtomicOps.dom o).denote) (hx : BShpOK L _ s x)
    (hx' : BShpOK L _ s' (pqAtomicOps.eval o x)) :
    (pqAuthEMF w).opX o x ≤ f.eval F M L := by
  have hT := pqAuthEMF_opTableOKSize_opB w hw o hB x
  cases o
  case bytesEq m n =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.eval L := hx.1
    have h2 : b.length ≤ s.2.eval L := hx.2
    have hE : (pqAuthEMF w).opX (.bytesEq m n) (a, b) ≤ 139 * (min a.length b.length / w + 1) :=
      pqEMF_opX_bytesEq_le w m n a b
    exact le_trans hE (eqFuel_ok F M L hw _ _ (BLin.pick_ok L h1 h2))
  case pbytesEq m n =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.eval L := hx.1
    have h2 : b.length ≤ s.2.eval L := hx.2
    have hE : (pqAuthEMF w).opX (.pbytesEq m n) (a, b) ≤ 139 * (min a.length b.length / w + 1) :=
      pqEMF_opX_pbytesEq_le w m n a b
    exact le_trans hE (eqFuel_ok F M L hw _ _ (BLin.pick_ok L h1 h2))
  case bytesLtOp m n =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.eval L := hx.1
    have h2 : b.length ≤ s.2.eval L := hx.2
    have hp := BLin.pick_ok L h1 h2
    have hlt : (pqAuthEMF w).opX (.bytesLtOp m n) (a, b) ≤ 63 * min a.length b.length + 86 :=
      pqEMF_opX_bytesLtOp_le w m n a b
    simp only [ltFuel, FuelPoly.eval, FuelPoly.lin, BLin.eval] at hp ⊢
    have e : 63 * (BLin.pick s.1 s.2).kq * L = 63 * ((BLin.pick s.1 s.2).kq * L) := by ring
    rw [e]; omega
  case pbytesWiden m n =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    have hE : (pqAuthEMF w).opX (.pbytesWiden m n) x = 6 := pqEMF_opX_pbytesWiden w m n x
    rw [hE]; simp [FuelPoly.eval, FuelPoly.const]
  case pbytesToBytes m =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    have hE : (pqAuthEMF w).opX (.pbytesToBytes m) x = 6 := pqEMF_opX_pbytesToBytes w m x
    rw [hE]; simp [FuelPoly.eval, FuelPoly.const]
  case pbytesLen m =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    have hE : (pqAuthEMF w).opX (.pbytesLen m) x = 13 := pqEMF_opX_pbytesLen w m x
    rw [hE]; simp [FuelPoly.eval, FuelPoly.const]
  case pu32OfNat =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    have hE : (pqAuthEMF w).opX .pu32OfNat x = 16 := pqEMF_opX_pu32OfNat w x
    rw [hE]; simp [FuelPoly.eval, FuelPoly.const]
  case bv256ToPbytes32 =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    have hE : (pqAuthEMF w).opX .bv256ToPbytes32 x = 1436 := pqEMF_opX_bv256ToPbytes32 w x
    rw [hE]; simp [FuelPoly.eval, FuelPoly.const]
  case pbytesTakeK n k =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    have h1 : x.length ≤ s.c + s.kq * L := hx
    have hE : (pqAuthEMF w).opX (.pbytesTakeK n k) x = 38 * x.length + 66 :=
      pqEMF_opX_pbytesTakeK w n k x
    rw [hE]; simp only [FuelPoly.eval, FuelPoly.lin]
    have e : 38 * s.kq * L = 38 * (s.kq * L) := by ring
    rw [e]; omega
  case pbytesDrop n =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    obtain ⟨k, bs⟩ := x
    have h1 : bs.length ≤ s.2.c + s.2.kq * L := hx.2
    have hE : (pqAuthEMF w).opX (.pbytesDrop n) (k, bs) = 38 * bs.length + 66 :=
      pqEMF_opX_pbytesDrop w n k bs
    rw [hE]; simp only [FuelPoly.eval, FuelPoly.lin]
    have e : 38 * s.2.kq * L = 38 * (s.2.kq * L) := by ring
    rw [e]; omega
  case pbytesCons b n =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    have h1 : x.length ≤ s.c + s.kq * L := hx
    have hE : (pqAuthEMF w).opX (.pbytesCons b n) x = 38 * x.length + 66 :=
      pqEMF_opX_pbytesCons w b n x
    rw [hE]; simp only [FuelPoly.eval, FuelPoly.lin]
    have e : 38 * s.kq * L = 38 * (s.kq * L) := by ring
    rw [e]; omega
  case pbytesCat m n =>
    simp only [auMkOpFuel, Option.some.injEq] at hf; subst hf
    obtain ⟨a, b⟩ := x
    have h1 : a.length ≤ s.1.c + s.1.kq * L := hx.1
    have h2 : b.length ≤ s.2.c + s.2.kq * L := hx.2
    have hE : (pqAuthEMF w).opX (.pbytesCat m n) (a, b) = 38 * (a.length + b.length) + 66 :=
      pqEMF_opX_pbytesCat w m n a b
    rw [hE]; simp only [FuelPoly.eval, FuelPoly.lin]
    have e : 38 * (s.1.kq + s.2.kq) * L = 38 * (s.1.kq * L) + 38 * (s.2.kq * L) := by ring
    rw [e]; omega
  all_goals exact le_trans hT (genFuel_ok F M L _ s s' f hf x hx hx')

/-- **Operator hook soundness** of `auMkOpH` against the raw tight site weights
(`(pqAuthEMF w).opX`), for every `64 ≤ w`. -/
theorem auMkOpH_ok {w : ℕ} (hw : 64 ≤ w) : OpHookOK F M L (auMkRawTightSiteD w).f auMkOpH := by
  intro o s r hr x hx
  unfold auMkOpH at hr
  by_cases hB : pqAuthMFOpB o = true
  swap
  · simp [hB] at hr
  simp only [hB, ite_true] at hr
  cases hs : auMkOutShp o s with
  | none => simp [hs] at hr
  | some s' =>
    cases hf : auMkOpFuel o s s' with
    | none => simp [hs, hf] at hr
    | some f =>
      simp only [hs, hf, Option.some.injEq] at hr; subst hr
      have hx' := auMkOutShp_ok L o s s' hs x hx
      exact ⟨auMkOpFuel_ok F M L hw o hB s s' f hf x hx hx', hx'⟩

end OpHookSound2

end Computational.Proofs.WordRAM.Form1.Pqxdh.AuthMkSimDynXHooks
