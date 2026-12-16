/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixPhaseHalt  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Composition.ModelSessLeafLink  -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.CompositionHaltedWitness
import Computational.Proofs.WordRAM.Compile.CodeSize
import Computational.Proofs.WordRAM.Compile.CodeSizeDepth
import Computational.Proofs.WordRAM.Compile.CodeSizeFuel
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.CompileSim2On
import Computational.Proofs.WordRAM.Compile.ExprCompile
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Compile.MacroWord.Ser
import Computational.Proofs.WordRAM.Compile.NatRange
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds
import Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
import Computational.Proofs.WordRAM.Form1.Composition.HaltedInst
import Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Form1.Composition.Inst2
import Computational.Proofs.WordRAM.Form1.Composition.PureifyOps
import Computational.Proofs.WordRAM.Native.PqLay

/-!
# Guarded 2-Stage Prefix Reduction Definitions & Cost/Size Bounds (`HaltedPrefixGuardedDefs`, #67)

Untrusted, proofs only (`Computational/Proofs/`). Pure 32-byte bundle-key guard
(`Bundle32OkProp`, `bundle32OkPureE`, `qEncBundle32OkPureE`), guarded 2-stage reduction
(`guardPurePrefixRed2`, `haltedPurePrefixRed2Guarded`), and syntactic size/node/cost bounds.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs

open scoped BigOperators ENNReal
open OracleComp OracleSpec
open _root_.SignalPqxdh (PreKeyBundleInput QueryBudget Setup)
open _root_.SignalPqxdh.Security.Abstract (SetupFits32)
open _root_.CryptoGames.LibsignalSession (maxForwardJumps)
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Env Expr Iface TwoStageCostedReduction Ty
  atomicPureOps atomicSig bits bundleT bundleV keyIndQenc prefixCtxT)
open CryptoVerification.E2E (bhE2ECostBudget bhE2ECostBudgetMin bhE2ECostBudgetSplit
  bhE2ECostBudgetByKindN bhKindCounts e2eTargetGameCodec)
open CryptoVerification.E2E.RAM (BhG MPrimG ModelPrimArgs SessG modelRAMTime modelRAMTimeByKind)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)
open Computational.Proofs.WordRAM.Compile.ExprCompile (exprExtra)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompBounds (exprCostAtL
  haltedPurePrefixRed2Cd_perKind_cost_le haltedPurePrefixRed2Cd_size_and_nodes_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompNativeChain
  (haltedPurePrefixRed2Sat_eq_cd)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedCompPureKit (compTwoOpsInst)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedInst (e2eTargetGameCodecSat
  e2eTargetGameCodecSat_qenc_inl e2eTargetGameCodecSat_qenc_inr haltedPurePrefixRed2Sat
  haltedPurePrefixRed2Sat_opSize_le_cap haltedPurePrefixRed2Sat_queriesIn_active
  haltedPurePrefixRed2Sat_totalCost_le)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedNativeHolesInst (extraTblOfTwoOps)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixQueryShp
  sat_prefixQueryShp_of_qIn uniformShp)
open Computational.Proofs.WordRAM.Form1.Composition.Inst1 (e2eActiveTag hwPos)
open Computational.Proofs.WordRAM.Form1.Composition.Inst2 (prefixLiftIface)
open Computational.Proofs.WordRAM.Form1.Composition.PureifyOps (compFullEMF compOpSizeCap)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)

/-! ## §1. Pure 32-Byte Bundle-Key Length Guard (`Bundle32OkProp`, `qEncBundle32OkPureE`) -/

/-- Exact shallow predicate characterizing when a `BhG S ℓ` query `t` passes the 32-byte bundle
public-key length check on `.initiateOPK` / `.initiateNoOPK` (and `True` on all other branches). -/
@[expose] def Bundle32OkProp {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) : Prop :=
  match t with
  | .inl (.inl (.initiateOPK _ _ b)) =>
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ o ∈ b.opkB?, o.2.length = 32
  | .inl (.inl (.initiateNoOPK _ _ b)) =>
      b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ o ∈ b.opkB?, o.2.length = 32
  | _ => True

instance instDecidableBundle32OkProp {S : Setup} {ℓ : ℕ} (t : (BhG S ℓ).Domain) :
    Decidable (Bundle32OkProp t) := by
  unfold Bundle32OkProp
  rcases t with (kq | _) | _
  · cases kq with
    | initiateOPK _ _ b | initiateNoOPK _ _ b =>
        rcases hb : b.opkB? with _ | o
        · exact decidable_of_iff (b.ikB.length = 32 ∧ b.spkB.length = 32)
            (by simp [hb, Option.mem_def])
        · exact decidable_of_iff (b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ o.2.length = 32)
            (by simp [hb, Option.mem_def])
    | _ => exact isTrue trivial
  · exact isTrue trivial
  · exact isTrue trivial

abbrev pbytesLen32PureOp {ℓ : ℕ} {Pt : Type} : (atomicPureOps ℓ Pt).Op :=
  AtomicPureOp.pbytesLen 32

/-- Pure `atomicPureOps` expression checking `ikB.length = 32 ∧ spkB.length = 32 ∧
(∀ o ∈ opkB?, o.2.length = 32)` on `bE : Expr (atomicPureOps ℓ Pt) Γ bundleT`. -/
@[expose] def bundle32OkPureE (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) :
    Expr (atomicPureOps ℓ Pt) Γ .bool :=
  .letE bE
    (.and
      (.and
        (.eqN (.op pbytesLen32PureOp (.fst (.var .zero))) (.nat 32))
        (.eqN (.op pbytesLen32PureOp (.fst (.snd (.snd (.var .zero))))) (.nat 32)))
      (.caseOpt (.fst (.snd (.snd (.snd (.snd (.var .zero))))))
        (.bool true)
        (.eqN (.op pbytesLen32PureOp (.snd (.var .zero))) (.nat 32))))

/-- Pure `atomicPureOps` guard expression over `[σ, (e2eTargetGameCodec S ℓ Pt).Q]` (which has the
exact same context type as `[σ, (e2eTargetGameCodecSat S ℓ Pt w).Q]`). -/
@[expose] def qEncBundle32OkPureE (S : Setup) (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {σ : Ty (atomicSig ℓ Pt)} :
    Expr (atomicPureOps ℓ Pt) [σ, (e2eTargetGameCodec S ℓ Pt).Q] .bool :=
  .caseSum (.var (.succ .zero))
    (.caseSum (.var .zero)
      (.caseSum (.var .zero) (.bool true)
        (.caseSum (.var .zero) (.bool true)
          (.caseSum (.var .zero) (.bool true)
            (.caseSum (.var .zero) (.bool true)
              (.caseSum (.var .zero) (bundle32OkPureE ℓ Pt (.snd (.snd (.var .zero))))
                (.caseSum (.var .zero) (bundle32OkPureE ℓ Pt (.snd (.snd (.var .zero))))
                  (.bool true)))))))
      (.bool true))
    (.bool true)

theorem bundle32OkPureE_eval (ℓ : ℕ) (Pt : Type) [BitCodec Pt]
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
    (b : PreKeyBundleInput) (hb : bE.eval ρ = bundleV b) :
    (bundle32OkPureE ℓ Pt bE).eval ρ =
      decide (b.ikB.length = 32 ∧ b.spkB.length = 32 ∧ ∀ o ∈ b.opkB?, o.2.length = 32) := by
  rcases b with ⟨ikB, spkId, spkB, spkSig, _ | ⟨oid, opkB⟩, pqspkId, pqspkB, pqspkSig⟩ <;>
    (unfold bundle32OkPureE pbytesLen32PureOp; apply Bool.eq_iff_iff.mpr;
     simp [Expr.eval, atomicPureOps, AtomicPureOp.eval, hb, bundleV, and_assoc])

theorem qEncBundle32OkPureE_eval {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (t : (BhG S ℓ).Domain) :
    (qEncBundle32OkPureE S ℓ Pt (σ := σ)).eval
        (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) =
      decide (Bundle32OkProp t) := by
  rcases t with (kq | cq) | ⟨i, sq⟩
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)]
    cases kq with
    | initiateOPK _ _ b | initiateNoOPK _ _ b =>
        change (bundle32OkPureE ℓ Pt (.snd (.snd (.var .zero)))).eval _ = _
        rw [bundle32OkPureE_eval ℓ Pt _ _ b rfl]; simp only [Bundle32OkProp, decide_eq_decide]
    | _ => rfl
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr cq)]; rfl
  · rw [e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq]; rfl

theorem qEncBundle32OkPureE_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    (qEncBundle32OkPureE S ℓ Pt (σ := σ)).cost ≤ 90 := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, pbytesLen32PureOp, Expr.cost, atomicPureOps,
    AtomicPureOp.cost]; decide

theorem qEncBundle32OkPureE_size_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    (qEncBundle32OkPureE S ℓ Pt (σ := σ)).size ≤ 180 := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, pbytesLen32PureOp, Expr.size, atomicPureOps,
    AtomicPureOp.opSize, bits]; decide

theorem qEncBundle32OkPureE_nodes_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    exprNodes (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ≤ 110 := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, exprNodes]; decide

theorem qEncBundle32OkPureE_exprOps_cap {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) {σ : Ty (atomicSig ℓ Pt)} :
    ExprOps (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      (qEncBundle32OkPureE S ℓ Pt (σ := σ)) := by
  dsimp only [qEncBundle32OkPureE, bundle32OkPureE, pbytesLen32PureOp, ExprOps, atomicPureOps,
    AtomicPureOp.opSize, compOpSizeCap]; decide

theorem qEncBundle32OkPureE_roQuery_costAtL_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (sec : SignalPqxdh.Bytes) :
    exprCostAtL (qEncBundle32OkPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) ≤
      20 := by
  rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl (.roQuery sec))]
  exact show (17 : ℕ) ≤ 20 by decide

theorem qEncBundle32OkPureE_exprExtra_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) {σ : Ty (atomicSig ℓ Pt)}
    (ρ : Env [σ, (e2eTargetGameCodec S ℓ Pt).Q]) :
    exprExtra (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (qEncBundle32OkPureE S ℓ Pt (σ := σ)) ρ ≤ 39 := by
  have hop : ∀ xs : List UInt8,
      (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin))).opX
        pbytesLen32PureOp xs = 13 := fun _ => rfl
  rcases ρ with _ | ⟨s, _ | ⟨(((_ | _ | _ | _ | ⟨_, _, bnd⟩ | ⟨_, _, bnd⟩ | _) | _) | _), _⟩⟩
  all_goals first
    | (rcases bnd with ⟨_, _, _, _, _ | o, _, _, _⟩ <;>
        simp only [qEncBundle32OkPureE, bundle32OkPureE, exprExtra, Expr.eval, Env.get,
          Sum.elim, Option.elim, hop] <;> omega)
    | (simp only [qEncBundle32OkPureE, exprExtra, Expr.eval, Env.get, Sum.elim]; omega)

theorem qEncBundle32OkPureE_roQuery_exprExtra_eq_zero {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ) (hWin : RAMWordWindow w) {σ : Ty (atomicSig ℓ Pt)}
    (s : σ.denote) (sec : SignalPqxdh.Bytes) :
    exprExtra (compFullEMF ℓ Pt w (extraTblOfTwoOps (compTwoOpsInst ℓ Pt w hWin)))
      (qEncBundle32OkPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl (.roQuery sec)))) .nil)) =
      0 := by
  rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl (.roQuery sec))]; rfl

private theorem bundle_pbytes32_fitsW_of_sat {ℓ w nIO : ℕ} {Pt : Type} [BitCodec Pt]
    (hw64 : 64 ≤ w) (hIO512 : 512 ≤ nIO) (h16 : 16 * w * (nIO + 3) < 2 ^ w)
    (xs : SignalPqxdh.Bytes)
    (hsat : Sat (aEnc ℓ Pt) (Ty.base (S := atomicSig ℓ Pt) (AtomicSort.pbytes 32))
      (uniformShp (2 ^ (w - 2)) 0 nIO nIO (Ty.base (S := atomicSig ℓ Pt) (.pbytes 32))) xs) :
    Fits w 32 ∧ Fits w xs.length ∧
      Fits w (opFitsK * w * ((xs.length + 31) / 32 + 1 + (bits xs.length / 256 + 1) + 1)) := by
  have h2pow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hbits : (aEnc ℓ Pt (AtomicSort.pbytes 32) xs).length = 9 * xs.length + 1 :=
    Computational.Proofs.WordRAM.Native.PqLay.pb_encode_length 32 xs
  have hlen : xs.length ≤ nIO := by have h2 := hsat.2; dsimp only [uniformShp] at h2; omega
  have hlog : bits xs.length ≤ xs.length + 1 :=
    Nat.add_le_add_right (Nat.log_le_self 2 xs.length) 1
  have hmul : opFitsK * w * ((xs.length + 31) / 32 + 1 + (bits xs.length / 256 + 1) + 1) ≤
      16 * w * (nIO + 3) := Nat.mul_le_mul_left (16 * w) (by omega)
  refine ⟨lt_of_lt_of_le (by decide : 32 < 2 ^ 64) h2pow, ?_, lt_of_le_of_lt hmul h16⟩
  exact lt_of_lt_of_le (by nlinarith : xs.length < 16 * w * (nIO + 3)) (le_of_lt h16)

theorem qEncBundle32OkPureE_exprFitsW {Pt : Type} [BitCodec Pt]
    (S : Setup) (hS : SetupFits32 S) (ℓ w nIO : ℕ) (hw64 : 64 ≤ w) (hIO512 : 512 ≤ nIO)
    (h16 : 16 * w * (nIO + 3) < 2 ^ w)
    {σ : Ty (atomicSig ℓ Pt)} (s : σ.denote) (t : (BhG S ℓ).Domain)
    (ht : (BitCodec.encode t).length ≤ nIO) :
    exprFitsW w (@sEnc (atomicSig ℓ Pt) _) (qEncBundle32OkPureE S ℓ Pt (σ := σ))
      (.cons s (.cons ((e2eTargetGameCodecSat S ℓ Pt w).qenc t) .nil)) := by
  have h32 : Fits w 32 := lt_of_lt_of_le (by decide : 32 < 2 ^ 64) (Nat.pow_le_pow_right (by decide) hw64)
  have hSatQ := sat_prefixQueryShp_of_qIn (Pt := Pt) hS hw64 hIO512 t ht
  have hBnd : ∀ {Γ : List (Ty (atomicSig ℓ Pt))}
      (bE : Expr (atomicPureOps ℓ Pt) Γ (bundleT (ℓ := ℓ) (Pt := Pt))) (ρ : Env Γ)
      (bnd : PreKeyBundleInput),
      exprFitsW w (@sEnc (atomicSig ℓ Pt) _) bE ρ → bE.eval ρ = bundleV bnd →
      Sat (aEnc ℓ Pt) (bundleT (ℓ := ℓ) (Pt := Pt))
        (uniformShp (2 ^ (w - 2)) 0 nIO nIO (bundleT (ℓ := ℓ) (Pt := Pt))) (bundleV bnd) →
      exprFitsW w (@sEnc (atomicSig ℓ Pt) _) (bundle32OkPureE ℓ Pt bE) ρ := by
    intro Γ bE ρ ⟨ikB, spkId, spkB, spkSig, opkB?, pqspkId, pqspkB, pqspkSig⟩ hbFits hbEval hbSat
    have hfIk := bundle_pbytes32_fitsW_of_sat hw64 hIO512 h16 ikB hbSat.1
    have hfSpk := bundle_pbytes32_fitsW_of_sat hw64 hIO512 h16 spkB hbSat.2.2.1
    dsimp only [bundle32OkPureE, pbytesLen32PureOp, exprFitsW, ValFitsW, Expr.eval, Env.get, sEnc,
      atomicSig, AtomicSort.blocks, AtomicSort.io, atomicPureOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, _root_.ReductionDsl.Ops.ioW, _root_.ReductionDsl.Ty.io]
    rw [hbEval]; dsimp only [bundleV]
    refine ⟨hbFits, ⟨⟨⟨trivial, hfIk.2.1, hfIk.2.2⟩, h32⟩, ⟨⟨trivial, hfSpk.2.1, hfSpk.2.2⟩, h32⟩⟩,
      trivial, ?_⟩
    rcases opkB? with _ | ⟨_, opkB⟩
    · trivial
    · have hfO := bundle_pbytes32_fitsW_of_sat hw64 hIO512 h16 opkB hbSat.2.2.2.2.1.2
      exact ⟨⟨trivial, hfO.2.1, hfO.2.2⟩, h32⟩
  rcases t with (kq | cq) | ⟨i, sq⟩
  · have hqEq := e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inl kq)
    change Sat (aEnc ℓ Pt) (e2eTargetGameCodec S ℓ Pt).Q (prefixQueryShp S ℓ w nIO Pt)
      ((e2eTargetGameCodecSat S ℓ Pt w).qenc (.inl (.inl kq))) at hSatQ
    rw [hqEq] at hSatQ ⊢
    cases kq with
    | initiateOPK _ _ bnd =>
        dsimp only [prefixQueryShp, e2eTargetGameCodec, keyIndQenc, uniformShp, Sat] at hSatQ
        dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, keyIndQenc, exprFitsW, Expr.eval]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          hBnd _ _ bnd trivial rfl hSatQ.2.2⟩
    | initiateNoOPK _ _ bnd =>
        dsimp only [prefixQueryShp, e2eTargetGameCodec, keyIndQenc, uniformShp, Sat] at hSatQ
        dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, keyIndQenc, exprFitsW, Expr.eval]
        exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
          hBnd _ _ bnd trivial rfl hSatQ.2.2⟩
    | _ => dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, keyIndQenc, exprFitsW, Expr.eval]; trivial
  · rw [e2eTargetGameCodecSat_qenc_inl S ℓ Pt w (.inr cq)]
    dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, exprFitsW, Expr.eval]; trivial
  · rw [e2eTargetGameCodecSat_qenc_inr S ℓ Pt w i sq]
    dsimp only [qEncBundle32OkPureE, e2eTargetGameCodec, exprFitsW, Expr.eval]; trivial

/-! ## §2a. Guarded 2-Stage Reduction (`guardPurePrefixRed2`, `haltedPurePrefixRed2Guarded`) -/

local macro "PurePfxRed2T" S:term:max ℓ:term:max Pt:term:max w:term:max I:term:max : term =>
  `(TwoStageCostedReduction (atomicPureOps $ℓ $Pt) $I (BhG $S $ℓ) (e2eTargetGameCodecSat $S $ℓ $Pt $w)
    .unit .unit .bool (prefixCtxT (ℓ := $ℓ) (Pt := $Pt)) .bool .bool)

/-- Wraps any 2-stage `atomicPureOps` prefix reduction `Rp` with `qEncBundle32OkPureE` on
`handlePre` and `handlePost`, returning `.noneResp` and unchanged state `.var .zero` on malformed
non-32-byte bundle public keys. -/
@[expose] def guardPurePrefixRed2 {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : PurePfxRed2T S ℓ Pt w I) : PurePfxRed2T S ℓ Pt w I where
  σ := Rp.σ; π := Rp.π; init := Rp.init
  handlePre := .ite (qEncBundle32OkPureE S ℓ Pt) Rp.handlePre
    (.ret (.inl (.pair (.inl (.inl (.inl .unit))) (.var .zero))))
  chDone := Rp.chDone; resume := Rp.resume
  handlePost := .ite (qEncBundle32OkPureE S ℓ Pt) Rp.handlePost
    (.ret (.pair (.inl (.inl (.inl .unit))) (.var .zero)))
  finish := Rp.finish

/-- Concrete guarded 2-stage `atomicPureOps` reduction for `redsHalted.prefixRed k`. -/
@[expose] def haltedPurePrefixRed2Guarded {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    PurePfxRed2T S ℓ Pt w (prefixLiftIface ℓ Pt MP w hw0) :=
  guardPurePrefixRed2 S ℓ w (haltedPurePrefixRed2Sat S ℓ MP qep w hw0 b qStart qDR qInst k)

section GuardProps
variable {Pt : Type} [BitCodec Pt] (S : Setup) (ℓ w : ℕ)
  {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}

theorem guardPurePrefixRed2_handlePre_cost_le (Rp : PurePfxRed2T S ℓ Pt w I) :
    (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost ≤ Rp.handlePre.cost + 110 := by
  have hc := qEncBundle32OkPureE_cost_le (Pt := Pt) S ℓ (σ := Rp.σ)
  change (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).cost + max Rp.handlePre.cost 8 + 1 ≤ _; omega

theorem guardPurePrefixRed2_handlePost_cost_le (Rp : PurePfxRed2T S ℓ Pt w I) :
    (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost ≤ Rp.handlePost.cost + 110 := by
  have hc := qEncBundle32OkPureE_cost_le (Pt := Pt) S ℓ (σ := Rp.σ)
  change (qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).cost + max Rp.handlePost.cost 7 + 1 ≤ _; omega

theorem guardPurePrefixRed2_size_le (Rp : PurePfxRed2T S ℓ Pt w I) :
    (guardPurePrefixRed2 S ℓ w Rp).size ≤ Rp.size + 400 := by
  have hs := qEncBundle32OkPureE_size_le (Pt := Pt) S ℓ (σ := Rp.σ)
  change Rp.init.size + ((qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).size + Rp.handlePre.size + 8 + 1) +
    Rp.chDone.size + Rp.resume.size +
    ((qEncBundle32OkPureE S ℓ Pt (σ := Rp.σ)).size + Rp.handlePost.size + 7 + 1) + Rp.finish.size ≤
    Rp.init.size + Rp.handlePre.size + Rp.chDone.size + Rp.resume.size + Rp.handlePost.size +
    Rp.finish.size + 400; omega

theorem guardPurePrefixRed2_nodes_le (Rp : PurePfxRed2T S ℓ Pt w I) :
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
      compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤
    compNodes Rp.init + compNodes Rp.handlePre + compNodes Rp.chDone +
      compNodes Rp.resume + compNodes Rp.handlePost + compNodes Rp.finish + 250 := by
  dsimp only [guardPurePrefixRed2, compNodes, exprNodes, qEncBundle32OkPureE, bundle32OkPureE]; omega

private theorem guardPurePrefixRed2_opSize_le_cap (Rp : PurePfxRed2T S ℓ Pt w I)
    (h0 : Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) Rp) :
    Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap) (guardPurePrefixRed2 S ℓ w Rp) :=
  let hg := qEncBundle32OkPureE_exprOps_cap (Pt := Pt) S ℓ (σ := Rp.σ)
  ⟨h0.1, ⟨hg, h0.2.1, by simp [CompOps, ExprOps]⟩, h0.2.2.1, h0.2.2.2.1,
    ⟨hg, h0.2.2.2.2.1, by simp [CompOps, ExprOps]⟩, h0.2.2.2.2.2⟩

private theorem guardPurePrefixRed2_queriesIn {P_tag : I.Tag → Prop}
    (Rp : PurePfxRed2T S ℓ Pt w I) (h0 : RedQueriesIn2 P_tag Rp) :
    RedQueriesIn2 P_tag (guardPurePrefixRed2 S ℓ w Rp) :=
  ⟨h0.init, ⟨h0.handlePre, trivial⟩, h0.chDone, h0.resume, ⟨h0.handlePost, trivial⟩, h0.finish⟩

end GuardProps

theorem haltedPurePrefixRed2Guarded_opSize_le_cap {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w n : ℕ)
    (hw : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs n + modelRAMTimeByKind S ℓ qep b qStart qs n)) n) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    Red2Ops (fun o => (atomicPureOps ℓ Pt).opSize o ≤ compOpSizeCap)
      (haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hw) b qStart qDR qInst k) :=
  guardPurePrefixRed2_opSize_le_cap S ℓ w _
    (haltedPurePrefixRed2Sat_opSize_le_cap S ℓ MP qep w n hw b qStart qs hk hW)

theorem haltedPurePrefixRed2Guarded_queriesIn_active {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart qDR qInst k : ℕ) :
    RedQueriesIn2 e2eActiveTag
      (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k) :=
  guardPurePrefixRed2_queriesIn S ℓ w _
    (haltedPurePrefixRed2Sat_queriesIn_active S ℓ MP qep w hw0 b qStart qDR qInst k)

theorem haltedPurePrefixRed2Guarded_size_and_nodes_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w nIO : ℕ)
    (hWin : RAMWordWindow w) (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ)
    {k : ℕ} (hk : k < qStart)
    (hW : RAMWidthOK w
      (2 * (modelRAMTime S ℓ qep b qStart qs nIO + modelRAMTimeByKind S ℓ qep b qStart qs nIO))
      nIO) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k
    Rp'.size ≤ 108001000 ∧
      compNodes Rp'.init + compNodes Rp'.handlePre + compNodes Rp'.chDone +
        compNodes Rp'.resume + compNodes Rp'.handlePost + compNodes Rp'.finish ≤ 108001000 := by
  intro qDR qInst Rp'
  have hSz := haltedPurePrefixRed2Cd_size_and_nodes_le S ℓ Pt MP qep w nIO hWin b qStart qs hk
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl hW
  dsimp only at hSz; rw [← haltedPurePrefixRed2Sat_eq_cd] at hSz
  have hG := guardPurePrefixRed2_size_le S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
  have hN := guardPurePrefixRed2_nodes_le S ℓ w
    (haltedPurePrefixRed2Sat S ℓ MP qep w (hwPos hWin) b qStart qDR qInst k)
  dsimp only at hN; dsimp only [Rp', haltedPurePrefixRed2Guarded]
  exact ⟨hG.trans (by linarith [hSz.1]), hN.trans (by linarith [hSz.2])⟩

private theorem mul_pow_le {c p q a b x y : ℕ} (hc : c = a * b) (ha : a ≤ p) (hb : b ≤ y)
    (hq : q ≤ x) : c * q ≤ (p * x) * y := by
  calc c * q = (a * q) * b := by rw [hc]; ring
    _ ≤ (p * x) * y := Nat.mul_le_mul (Nat.mul_le_mul ha hq) hb

theorem bhE2ECostBudgetSplit_ge_qTot (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    25600000 * (b.q_total + qStart + qDR + 1) ≤
      bhE2ECostBudgetSplit S b qStart qDR qInst qep ℓ := by
  dsimp only [bhE2ECostBudgetSplit, maxForwardJumps]
  exact (mul_pow_le (a := 1024) (b := 25000) (by norm_num) (by decide)
    (by generalize Nat.log 2 qep = lg; omega) le_rfl).trans (Nat.le_add_right _ _)

theorem bhE2ECostBudget_ge_qTot (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    25600000 * (b.q_total + qStart + qDR + 1) ≤
      bhE2ECostBudget S b qStart qDR qInst qep ℓ := by
  rw [Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.bhE2ECostBudget_eq_factors]
  exact (mul_pow_le (a := 1024) (b := 25000) (by norm_num) (by decide)
    (by unfold Computational.Proofs.E2E.Dsl.CompositionHaltedWitness.e2ePerStepWeightedFactor
          maxForwardJumps; omega) le_rfl).trans (Nat.le_add_right _ _)

theorem bhE2ECostBudgetMin_ge_qTot (S : Setup) (b : QueryBudget) (qStart qDR qInst qep ℓ : ℕ) :
    25600000 * (b.q_total + qStart + qDR + 1) ≤
      bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ :=
  Nat.le_min.mpr ⟨bhE2ECostBudget_ge_qTot S b qStart qDR qInst qep ℓ,
    bhE2ECostBudgetSplit_ge_qTot S b qStart qDR qInst qep ℓ⟩

theorem bhE2ECostBudgetByKindN_ge_counts (S : Setup) (b : QueryBudget)
    (qStart qDR qInst qep ℓ : ℕ) :
    let cnt := bhKindCounts b qStart qDR
    25600000 * (cnt 0 + 1) + 40960 * cnt 1 ≤
      bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  intro cnt; dsimp only [bhE2ECostBudgetByKindN, cnt, bhKindCounts, maxForwardJumps]
  have h1 := mul_pow_le (c := 25600000) (a := 1024) (b := 25000) (p := 2 ^ 10)
    (q := min b.q_on b.q_total + qStart + qDR + 1) (x := min b.q_on b.q_total + qStart + qDR + 1)
    (y := min b.q_on b.q_total + min (min b.q_on b.q_total) S.N_opk_tot +
      min qStart (min (min b.q_on b.q_total) S.N_send_tot) + qInst + Nat.log 2 qep +
      10 * (min (min b.q_on b.q_total) S.N_id + min (min b.q_on b.q_total) S.N_spk_tot +
        min (min b.q_on b.q_total) S.N_send_tot + min (min b.q_on b.q_total) S.N_recv_tot) +
      25000 + ℓ + 1)
    (by norm_num) (by decide) (by omega) le_rfl
  have h2 := mul_pow_le (c := 40960) (a := 8192) (b := 5) (p := 2 ^ 13)
    (q := min b.q_ro b.q_total) (x := min b.q_ro b.q_total + (min b.q_on b.q_total + qStart + qDR))
    (y := (Nat.log 2 (min b.q_ro b.q_total + 2 * (min b.q_on b.q_total + qStart + qDR) + 1) + 1) + 4)
    (by norm_num) (by decide) (by omega) (by omega)
  exact (Nat.add_le_add h1 h2).trans (Nat.le_add_right _ _)

private theorem guardPurePrefixRed2_totalCost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w qTot B : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : PurePfxRed2T S ℓ Pt w I)
    (h0 : Rp.totalCost qTot ≤ 122 * B) (hBud : 25600000 * (qTot + 1) ≤ B) :
    (guardPurePrefixRed2 S ℓ w Rp).totalCost qTot ≤ 123 * B := by
  have hPre := guardPurePrefixRed2_handlePre_cost_le S ℓ w Rp
  have hPost := guardPurePrefixRed2_handlePost_cost_le S ℓ w Rp
  have hmax : max I.uCost (max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
        (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost + (e2eTargetGameCodecSat S ℓ Pt w).codecCost) ≤
      max I.uCost (max Rp.handlePre.cost Rp.handlePost.cost +
        (e2eTargetGameCodecSat S ℓ Pt w).codecCost) + 110 := by omega
  have hmul : qTot * max I.uCost (max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
        (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost + (e2eTargetGameCodecSat S ℓ Pt w).codecCost) ≤
      qTot * max I.uCost (max Rp.handlePre.cost Rp.handlePost.cost +
        (e2eTargetGameCodecSat S ℓ Pt w).codecCost) + 110 * qTot := by
    calc qTot * _ ≤ qTot * (_ + 110) := Nat.mul_le_mul_left qTot hmax
      _ = _ := by ring
  dsimp only [TwoStageCostedReduction.totalCost] at h0 ⊢
  change Rp.init.cost + qTot * _ + max Rp.chDone.cost Rp.resume.cost + Rp.finish.cost ≤ _
  omega

theorem haltedPurePrefixRed2Guarded_totalCost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let qTot := b.q_total + qStart + qDR
    (haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k).totalCost qTot ≤
      123 * bhE2ECostBudgetMin S b qStart qDR qInst qep ℓ :=
  guardPurePrefixRed2_totalCost_le S ℓ w _ _ _
    (haltedPurePrefixRed2Sat_totalCost_le S ℓ MP qep w hw0 b qStart qs hk)
    (bhE2ECostBudgetMin_ge_qTot S b qStart _ _ qep ℓ)

private theorem guardPurePrefixRed2_perKind_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ w c0 c1 B : ℕ)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + (MPrimG ℓ Pt + SessG ℓ))}
    (Rp : PurePfxRed2T S ℓ Pt w I)
    (hCostL : (Rp.init.cost + Rp.chDone.cost + Rp.resume.cost + Rp.finish.cost) +
      c0 * max Rp.handlePre.cost Rp.handlePost.cost + c1 * (122 * 1689) ≤ 244 * B)
    (hBud : 25600000 * (c0 + 1) + 40960 * c1 ≤ B) :
    let Rp' := guardPurePrefixRed2 S ℓ w Rp
    (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      c0 * max Rp'.handlePre.cost Rp'.handlePost.cost + c1 * (122 * 1690) ≤ 245 * B := by
  have hPre := guardPurePrefixRed2_handlePre_cost_le S ℓ w Rp
  have hPost := guardPurePrefixRed2_handlePost_cost_le S ℓ w Rp
  have hmax : max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
      (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost ≤
      max Rp.handlePre.cost Rp.handlePost.cost + 110 := by omega
  have hmul0 : c0 * max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
      (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost ≤
      c0 * max Rp.handlePre.cost Rp.handlePost.cost + 110 * c0 := by
    calc c0 * _ ≤ c0 * (_ + 110) := Nat.mul_le_mul_left c0 hmax
      _ = _ := by ring
  change (Rp.init.cost + Rp.chDone.cost + Rp.resume.cost + Rp.finish.cost) +
    c0 * max (guardPurePrefixRed2 S ℓ w Rp).handlePre.cost
      (guardPurePrefixRed2 S ℓ w Rp).handlePost.cost + c1 * (122 * 1690) ≤ _
  omega

theorem haltedPurePrefixRed2Guarded_perKind_cost_le {Pt : Type} [BitCodec Pt]
    (S : Setup) (ℓ : ℕ) (MP : ModelPrimArgs ℓ Pt) (qep w : ℕ) (hw0 : 0 < w)
    (b : QueryBudget) (qStart : ℕ) (qs : ℕ → ℕ) {k : ℕ} (hk : k < qStart) :
    let qDR := ∑ i ∈ Finset.range qStart, qs i
    let qInst := Finset.sup (Finset.range qStart) qs
    let cnt := bhKindCounts b qStart qDR
    let Rp' := haltedPurePrefixRed2Guarded S ℓ MP qep w hw0 b qStart qDR qInst k
    (Rp'.init.cost + Rp'.chDone.cost + Rp'.resume.cost + Rp'.finish.cost) +
      cnt 0 * max Rp'.handlePre.cost Rp'.handlePost.cost + cnt 1 * (122 * 1690) ≤
      245 * bhE2ECostBudgetByKindN S b qStart qDR qInst qep ℓ := by
  have hCostL := haltedPurePrefixRed2Cd_perKind_cost_le S ℓ Pt MP qep w hw0 b qStart qs hk
    (e2eTargetGameCodecSat S ℓ Pt w) rfl rfl
    (by simp only [e2eTargetGameCodecSat, e2eTargetGameCodec]; decide)
  dsimp only at hCostL; rw [← haltedPurePrefixRed2Sat_eq_cd] at hCostL
  exact guardPurePrefixRed2_perKind_cost_le S ℓ w _ _ _ _ hCostL
    (bhE2ECostBudgetByKindN_ge_counts S b qStart _ _ qep ℓ)

end Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixGuardedDefs
