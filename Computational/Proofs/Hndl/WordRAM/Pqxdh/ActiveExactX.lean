/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Exact Extra-Time Bounds (`exactX`) for HNDL Active Reductions (`ActiveExactX`)

Untrusted, proof-side only (`std3` axioms only). Proves tight `CompXBExact.exactX` bounds for all
three phases (`init`, `handle` kind 0 / kind 1, `finish`) of both `hndlKemCcaRunRed` and
`hndlHkdfPrfRunRed` under `(pqEMF w, pqECNat{KemCca,HkdfPrf} w hw0 keyIndAnsCap)` and native
answer guards `hndl{KemCca,HkdfPrf}NativeAns keyIndAnsCap`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMWordWindow)
open _root_.ReductionDsl (AtomicPureOp AtomicSort Comp Env Expr FinT Iface Ops PB PTag PU32 Ty Var
  bits bundleT bundleV drKeyT hdrT hdrV keyIndCodec keyIndQenc keyIndQT keyIndRT pqAtomicOps
  pqAtomicSig pqKeyIndCodec sidT sidV)
open _root_.SignalPqxdh (Bytes KeyIndQuery PreKeyBundleInput QueryBudget Setup SetupFits32
  kyberCtLen kyberPkLen)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.SignalPqxdh.Security (keyIndQueryKind)
open _root_.SignalPqxdh.Security.RAM (keyIndGame)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK
  (dispatchKeyIndQ wkRen1)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename exprRename_eval liftRen)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra foldrX loopX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatReSamp
  pqECNatReSamp_queryX_bits_le pqECNatReSamp_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length
  keyIndGame_encQ_roQuery_len_ge pqEMF_opX_bv256ToPbytes32 pqEMF_opX_finVal_le_10k
  pqEMF_opX_of_pqMFOpB pqEMF_opX_pbytesCat pqEMF_opX_pbytesCons pqEMF_opX_pbytesDrop
  pqEMF_opX_pbytesEq_le pqEMF_opX_pbytesLen pqEMF_opX_pbytesLit_le pqEMF_opX_pbytesTakeK
  pqEMF_opX_pbytesToBytes pqEMF_opX_pbytesWiden pqEMF_opX_pu32Eq_le pqEMF_opX_pu32OfNat
  preKeyBundle_bytes_encode_len_ge)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (bv256ToVec32 encode_bv256ToVec32 hkdfPrfOracle
  kemCcaOracle pqHkdfPrfAnsBridge pqHkdfPrfIface pqHkdfPrfQuerySer pqKemCcaAnsBridge pqKemCcaIface
  pqKemCcaQuerySer)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileBase (pqECNatHkdfPrf pqECNatKemCca)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (hndlHkdfPrfNativeAns hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (HExt acceptCoreC activeMOn bindV buIkB
  buOpkB? buPqspkB buSpkB corruptIKArm eEmptyPb eFinVal ePbLen genOPKArm genSpkArm guardOnline
  hdEkAPk hdIkAPk hdKemCt hkdfPrfDecPlug hkdfPrfInitPlug hndlHkdfPrfHandleC hndlHkdfPrfInitC
  hndlKemCcaHandleC hndlStateT hv incOnState initPrinArm initiateCoreC kemCcaDecPlug kemCcaInitPlug
  kemChalInT letV mkState partnerKeysT pqOp prfCacheEntryT rNone registerKeyArm revealDhSecretsArm
  revealSessionKeyArm revealSpkSkArm roQueryArm sampBool sampIndex spkEntryT stCtrl stCtrs stOnCnt
  testSessionArm)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlStateInv
  PartnerKeysLenLe hkdfPrfAnsByteBound_of_native hndlKemCcaClampedInitC kemCcaAnsByteBound_of_native)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveCostX (compLoopLe exprLoopLe
  hndlFinishQuadC hndlFinishQuadC_loopLe hndlHkdfPrfHandleC_loopLe hndlHkdfPrfRunRed
  hndlKemCcaHandleC_loopLe hndlKemCcaRunRed hndlXFin)

/-! ## §1. `ValBytesLe`, `BShape`, & Pure-Op `(pqEMF w).opX` Bounds -/

section ValBytesAndOps

/-- Every `pbytes` leaf has length `≤ B` and every `fin n` leaf satisfies `n ≤ 2 ^ 32`. -/
private def ValBytesLe (B : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .unit, _ => True
  | .bool, _ => True
  | .nat, _ => True
  | .base (.pbytes _), bs => bs.length ≤ B
  | .base (.fin n), _ => n ≤ 2 ^ 32
  | .base _, _ => True
  | .prod a b, (x, y) => ValBytesLe B a x ∧ ValBytesLe B b y
  | .sum a _, .inl x => ValBytesLe B a x
  | .sum _ b, .inr y => ValBytesLe B b y
  | .opt _, none => True
  | .opt a, some x => ValBytesLe B a x
  | .list a, l => ∀ x ∈ l, ValBytesLe B a x
  | .tbl _, _ => True

private theorem ValBytesLe.mono {B₁ B₂ : ℕ} (h : B₁ ≤ B₂) :
    ∀ {t : Ty pqAtomicSig} {x : t.denote}, ValBytesLe B₁ t x → ValBytesLe B₂ t x := by
  intro t; induction t with
  | unit | bool | nat | tbl _ => intro _ _; trivial
  | base b =>
      cases b with
      | pbytes _ => exact fun hx => le_trans hx h
      | fin _ => exact id
      | _ => intro _ _; trivial
  | prod _ _ ih1 ih2 => exact fun ⟨hx, hy⟩ => ⟨ih1 hx, ih2 hy⟩
  | sum _ _ ih1 ih2 => intro x hx; cases x with | inl _ => exact ih1 hx | inr _ => exact ih2 hx
  | opt _ ih => intro x hx; cases x with | none => trivial | some _ => exact ih hx
  | list _ ih => exact fun hl x hx => ih (hl x hx)

/-- De Bruijn index as a `Nat`. -/
private def varIdx : {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Var Γ t → ℕ
  | _, _, .zero => 0
  | _, _, .succ v => varIdx v + 1

private inductive BShape where
  | any | sig | flat (B : ℕ) | pair (a b : BShape)
  deriving DecidableEq

private def BShape.mkPair : BShape → BShape → BShape
  | .flat x, .flat y => .flat (max x y)
  | a, b => .pair a b

private def BShape.fst : BShape → BShape
  | .flat B => .flat B | .pair a _ => a | _ => .any

private def BShape.snd : BShape → BShape
  | .flat B => .flat B | .pair _ b => b | _ => .any

private def BShape.flatten : BShape → BShape
  | .flat B => .flat B
  | .pair a b =>
      match a.flatten, b.flatten with
      | .flat x, .flat y => .flat (max x y)
      | _, _ => .any
  | _ => .any

private def BShape.flatMax (c : ℕ) : BShape → BShape
  | .flat B => .flat (max B c)
  | _ => .any

private def BShape.join : BShape → BShape → BShape
  | .flat a, .flat b => .flat (max a b)
  | .sig, .sig => .sig
  | .pair a1 b1, .pair a2 b2 => (a1.join a2).mkPair (b1.join b2)
  | _, _ => .any

private def BShape.le : BShape → BShape → Bool
  | _, .any => true
  | .flat a, .flat b => decide (a ≤ b)
  | .sig, .sig => true
  | .pair a1 b1, .pair a2 b2 => a1.le a2 && b1.le b2
  | .pair a1 b1, .flat b => a1.le (.flat b) && b1.le (.flat b)
  | _, _ => false

private def BShape.val (N : ℕ) : BShape → (t : Ty pqAtomicSig) → t.denote → Prop
  | .any, _, _ => True
  | .sig, .base (.pbytes _), bs => (BitCodec.encode bs).length ≤ N
  | .sig, _, _ => False
  | .flat B, t, v => ValBytesLe B t v
  | .pair a b, .prod t u, (x, y) => a.val N t x ∧ b.val N u y
  | .pair _ _, _, _ => False

private theorem BShape.val_mkPair {N : ℕ} {a b : BShape} {t u : Ty pqAtomicSig}
    {x : t.denote} {y : u.denote} (hx : a.val N t x) (hy : b.val N u y) :
    (a.mkPair b).val N (.prod t u) (x, y) := by
  cases a <;> cases b <;> first
    | exact ⟨hx, hy⟩
    | exact ⟨ValBytesLe.mono (le_max_left _ _) hx, ValBytesLe.mono (le_max_right _ _) hy⟩

private theorem BShape.val_fst {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig}
    {p : (Ty.prod t u).denote} (h : s.val N (.prod t u) p) : s.fst.val N t p.1 := by
  cases s <;> first | trivial | exact h.1

private theorem BShape.val_snd {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig}
    {p : (Ty.prod t u).denote} (h : s.val N (.prod t u) p) : s.snd.val N u p.2 := by
  cases s <;> first | trivial | exact h.2

private theorem BShape.flatten_cases : ∀ s : BShape, s.flatten = .any ∨ ∃ B, s.flatten = .flat B
  | .any | .sig => .inl rfl
  | .flat B => .inr ⟨B, rfl⟩
  | .pair a b => by
      dsimp only [BShape.flatten]
      rcases a.flatten_cases with ha | ⟨_, ha⟩ <;>
        rcases b.flatten_cases with hb | ⟨_, hb⟩ <;> simp [ha, hb]

private theorem BShape.val_flatten {N : ℕ} :
    ∀ {s : BShape} {t : Ty pqAtomicSig} {v : t.denote}, s.val N t v → s.flatten.val N t v
  | .any, _, _, _ | .sig, _, _, _ => trivial
  | .flat _, _, _, h => h
  | .pair a b, t, v, h => by
      cases t with
      | prod _ _ =>
          have ha := BShape.val_flatten h.1
          have hb := BShape.val_flatten h.2
          dsimp only [BShape.flatten]
          rcases a.flatten_cases with hfa | ⟨_, hfa⟩ <;>
            rcases b.flatten_cases with hfb | ⟨_, hfb⟩ <;>
            simp only [hfa, hfb, BShape.val] at ha hb ⊢
          exact ⟨ValBytesLe.mono (le_max_left _ _) ha, ValBytesLe.mono (le_max_right _ _) hb⟩
      | _ => exact False.elim h

private theorem BShape.val_flatten_wrap {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig}
    {x : t.denote} {y : u.denote} (hx : s.val N t x)
    (h : ∀ B, ValBytesLe B t x → ValBytesLe B u y) : s.flatten.val N u y := by
  have hfl := BShape.val_flatten hx
  rcases s.flatten_cases with hf | ⟨B, hf⟩
  · rw [hf]; trivial
  · rw [hf] at hfl ⊢; exact h B hfl

private theorem BShape.val_flatMax {N c : ℕ} {s : BShape} {t : Ty pqAtomicSig} {v : t.denote}
    (h : s.val N t v) : (s.flatMax c).val N t v := by
  cases s with
  | flat _ => exact ValBytesLe.mono (le_max_left _ _) h
  | _ => trivial

private theorem BShape.val_join {N : ℕ} :
    ∀ {a b : BShape} {t : Ty pqAtomicSig} {v : t.denote},
      a.val N t v ∨ b.val N t v → (a.join b).val N t v := by
  intro a; induction a with
  | any => intro b _ _ _; cases b <;> trivial
  | sig => intro b _ _ h; cases b <;> first | exact h.elim id id | trivial
  | flat _ =>
      intro b _ _ h; cases b with
      | flat _ =>
          exact h.elim (ValBytesLe.mono (le_max_left _ _)) (ValBytesLe.mono (le_max_right _ _))
      | _ => trivial
  | pair _ _ ih1 ih2 =>
      intro b t v h; cases b with
      | pair _ _ =>
          cases t with
          | prod _ _ =>
              exact BShape.val_mkPair
                (ih1 (h.elim (fun h => .inl h.1) (fun h => .inr h.1)))
                (ih2 (h.elim (fun h => .inl h.2) (fun h => .inr h.2)))
          | _ => exact h.elim False.elim False.elim
      | _ => trivial

private theorem BShape.val_of_le {N : ℕ} :
    ∀ {a b : BShape} {t : Ty pqAtomicSig} {v : t.denote},
      a.le b = true → a.val N t v → b.val N t v := by
  intro a; induction a with
  | any => intro b _ _ hle _; cases b with | any => trivial | _ => simp [BShape.le] at hle
  | sig => intro b _ _ hle hv; cases b with | any => trivial | sig => exact hv | _ => simp [BShape.le] at hle
  | flat _ =>
      intro b _ _ hle hv; cases b with
      | any => trivial
      | flat _ => exact ValBytesLe.mono (of_decide_eq_true hle) hv
      | _ => simp [BShape.le] at hle
  | pair _ _ ih1 ih2 =>
      intro b t v hle hv; cases b with
      | any => trivial
      | sig => simp [BShape.le] at hle
      | flat _ | pair _ _ =>
          cases t with
          | prod _ _ =>
              simp only [BShape.le, Bool.and_eq_true] at hle
              exact ⟨ih1 hle.1 hv.1, ih2 hle.2 hv.2⟩
          | _ => exact False.elim hv

private theorem BShape.val_opt_some {N : ℕ} {s : BShape} {t : Ty pqAtomicSig} {v : t.denote}
    (h : s.val N (.opt t) (some v)) : s.flatten.val N t v := by cases s <;> trivial

private theorem BShape.val_sum_inl {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig} {a : t.denote}
    (h : s.val N (.sum t u) (.inl a)) : s.flatten.val N t a := by cases s <;> trivial

private theorem BShape.val_sum_inr {N : ℕ} {s : BShape} {t u : Ty pqAtomicSig} {b : u.denote}
    (h : s.val N (.sum t u) (.inr b)) : s.flatten.val N u b := by cases s <;> trivial

private theorem BShape.val_list_mem {N : ℕ} {s : BShape} {t : Ty pqAtomicSig} {xs : List t.denote}
    (h : s.val N (.list t) xs) {x : t.denote} (hx : x ∈ xs) : s.flatten.val N t x := by
  cases s <;> first | trivial | exact h x hx

private theorem BShape.val_list_join {N : ℕ} {sa sb : BShape} {t : Ty pqAtomicSig}
    {xs : List t.denote} (h : ∀ x ∈ xs, sa.flatten.val N t x ∨ sb.flatten.val N t x) :
    (sa.flatten.join sb.flatten).val N (.list t) xs := by
  rcases sa.flatten_cases with hfa | ⟨_, hfa⟩ <;>
    rcases sb.flatten_cases with hfb | ⟨_, hfb⟩ <;>
    simp only [hfa, hfb, BShape.join, BShape.val]
  intro y hy
  rcases h y hy with ha | hb
  · rw [hfa] at ha; exact ValBytesLe.mono (le_max_left _ _) ha
  · rw [hfb] at hb; exact ValBytesLe.mono (le_max_right _ _) hb

private theorem BShape.val_take_direct {N : ℕ} {sl : BShape} {t : Ty pqAtomicSig}
    {k : ℕ} {xs : List t.denote} (hxs : sl.val N (.list t) xs) :
    sl.val N (.list t) (xs.take k) := by
  cases sl <;> first | trivial | exact fun y hy => hxs y (List.mem_of_mem_take hy)

private theorem BShape.val_map {N : ℕ} {sb : BShape} {α : Type} {t : Ty pqAtomicSig}
    {xs : List α} {f : α → t.denote} (hf : ∀ x ∈ xs, sb.val N t (f x)) :
    sb.flatten.val N (.list t) (xs.map f) := by
  rcases sb.flatten_cases with hfb | ⟨_, hfb⟩ <;> simp only [hfb, BShape.val]
  intro y hy; rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
  have h := BShape.val_flatten (hf x hx); rwa [hfb] at h

private def EnvShapeLe (N : ℕ) : List BShape → {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], [], .nil => True
  | s :: ss, t :: _, .cons x ρ => s.val N t x ∧ EnvShapeLe N ss ρ
  | _, _, _ => False

private theorem envShapeLe_get {N : ℕ} :
    ∀ {envS : List BShape} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (v : Var Γ t) {ρ : Env Γ},
      EnvShapeLe N envS ρ → (envS.getD (varIdx v) .any).val N t (ρ.get v)
  | _ :: _, _ :: _, _, .zero, .cons _ _, h => h.1
  | _ :: _, _ :: _, _, .succ v, .cons _ _, h => by simpa [varIdx] using envShapeLe_get v h.2
  | [], _ :: _, _, _, .cons _ _, h => False.elim h

private theorem pqEMF_opX_finEq_le_10k {w : ℕ} (hw : 64 ≤ w) {n : ℕ} (hn : n ≤ 2 ^ 32)
    (a b : Fin n) : (pqEMF w).opX (.finEq n) (a, b) ≤ 10000 := by
  have h := pqEMF_opX_of_pqMFOpB hw (.finEq n) rfl (a, b)
  have ha : bits a.val ≤ 33 :=
    (ReductionDsl.bits_mono (Nat.le_trans (Nat.le_of_lt a.isLt) hn)).trans (by decide)
  have hb : bits b.val ≤ 33 :=
    (ReductionDsl.bits_mono (Nat.le_trans (Nat.le_of_lt b.isLt) hn)).trans (by decide)
  dsimp only [Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz, Ops.ioW, pqAtomicOps,
    AtomicPureOp.cost, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
    Ty.io, pqAtomicSig, _root_.ReductionDsl.atomicSig, AtomicSort.io] at h
  exact h.trans (by omega)

private theorem pqEMF_opX_pbytesToBv256_le {w : ℕ} (hw : 64 ≤ w) (bs : Bytes) :
    (pqEMF w).opX .pbytesToBv256 bs ≤ 44 * bs.length + 50000 := by
  have h := pqEMF_opX_of_pqMFOpB hw .pbytesToBv256 rfl bs
  have hc : pqAtomicOps.cost .pbytesToBv256 = 32 := rfl
  have hsz : Computational.Proofs.WordRAM.Compile.PqDynSites.pqSz w .pbytesToBv256 bs =
      ((bs.length + 31) / 32 + 1) + 1 := rfl
  rw [hc, hsz] at h; exact h.trans (by omega)

/-- Per-op `(opXUpper, bOut, ok)` specification when the operand satisfies `ValBytesLe ba`. -/
private def opXSpec (o : AtomicPureOp) (ba : ℕ) : ℕ × ℕ × Bool :=
  match o with
  | .pbytesWiden _ _ => (6, ba, true)
  | .pbytesToBytes _ => (6, ba, true)
  | .pbytesLen _ => (13, 0, true)
  | .pu32OfNat => (16, 0, true)
  | .pu32Eq => (10000, 0, true)
  | .finVal _ => (10000, 0, true)
  | .finEq _ => (10000, 0, true)
  | .bv256ToPbytes32 => (1436, 32, true)
  | .pbytesToBv256 => (44 * ba + 50000, 0, true)
  | .pbytesCons _ _ => (38 * ba + 66, ba + 1, true)
  | .pbytesCat _ _ => (76 * ba + 66, 2 * ba, true)
  | .pbytesEq _ _ => (3 * ba + 139, 0, true)
  | .pbytesTakeK _ k => (38 * ba + 66, min k.val ba, true)
  | .pbytesDrop _ => (38 * ba + 66, ba, true)
  | .pbytesLit m v =>
      (1377 * (m.val + v.length) + 1377 * (2 + (v.length + 31) / 32),
        v.length, decide (v.length ≤ 36))
  | _ => (0, 0, false)

private theorem opXSpec_sound {w : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp) (ba : ℕ)
    (x : (pqAtomicOps.dom o).denote) (hx : ValBytesLe ba (pqAtomicOps.dom o) x)
    (hok : (opXSpec o ba).2.2 = true) :
    (pqEMF w).opX o x ≤ (opXSpec o ba).1 ∧
    ValBytesLe (opXSpec o ba).2.1 (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  cases o with
  | pbytesWiden _ _ => exact ⟨by rw [pqEMF_opX_pbytesWiden]; exact le_rfl, hx⟩
  | pbytesToBytes _ => exact ⟨by rw [pqEMF_opX_pbytesToBytes]; exact le_rfl, trivial⟩
  | pbytesLen _ => exact ⟨by rw [pqEMF_opX_pbytesLen]; exact le_rfl, trivial⟩
  | pu32OfNat => exact ⟨by rw [pqEMF_opX_pu32OfNat]; exact le_rfl, trivial⟩
  | pu32Eq => exact ⟨pqEMF_opX_pu32Eq_le hw x.1 x.2, trivial⟩
  | finVal _ => exact ⟨pqEMF_opX_finVal_le_10k hw hx x, trivial⟩
  | finEq _ => exact ⟨pqEMF_opX_finEq_le_10k hw hx.1 x.1 x.2, trivial⟩
  | bv256ToPbytes32 =>
      refine ⟨by rw [pqEMF_opX_bv256ToPbytes32]; exact le_rfl, ?_⟩
      change (SignalPqxdh.word256ToBytes x).length ≤ 32; simp [SignalPqxdh.word256ToBytes]
  | pbytesToBv256 =>
      have hx' : x.length ≤ ba := hx
      exact ⟨(pqEMF_opX_pbytesToBv256_le hw x).trans (by dsimp only [opXSpec]; omega), trivial⟩
  | pbytesCons b _ =>
      have hx' : x.length ≤ ba := hx
      exact ⟨by rw [pqEMF_opX_pbytesCons]; dsimp only [opXSpec]; omega,
        by change (b :: x).length ≤ ba + 1; simp only [List.length_cons]; omega⟩
  | pbytesCat _ _ =>
      have ha : x.1.length ≤ ba := hx.1; have hb : x.2.length ≤ ba := hx.2
      exact ⟨by rw [pqEMF_opX_pbytesCat]; dsimp only [opXSpec]; omega,
        by change (x.1 ++ x.2).length ≤ 2 * ba; rw [List.length_append]; omega⟩
  | pbytesEq m n =>
      have ha : x.1.length ≤ ba := hx.1
      have hdiv : min x.1.length x.2.length / w ≤ ba / 64 :=
        Nat.le_trans (Nat.div_le_div_right (Nat.le_trans (Nat.min_le_left _ _) ha))
          (Nat.div_le_div_left hw (by decide))
      exact ⟨(pqEMF_opX_pbytesEq_le w m n x.1 x.2).trans (by dsimp only [opXSpec]; omega), trivial⟩
  | pbytesTakeK _ k =>
      have hx' : x.length ≤ ba := hx
      exact ⟨by rw [pqEMF_opX_pbytesTakeK]; dsimp only [opXSpec]; omega,
        by change (x.take k.val).length ≤ min k.val ba; simp only [List.length_take]; omega⟩
  | pbytesDrop _ =>
      have hbs : x.2.length ≤ ba := hx.2
      exact ⟨by rw [pqEMF_opX_pbytesDrop]; dsimp only [opXSpec]; omega,
        by change (x.2.drop x.1).length ≤ ba; simp only [List.length_drop]; omega⟩
  | pbytesLit m v =>
      exact ⟨(pqEMF_opX_pbytesLit_le hw m v (of_decide_eq_true hok)).trans
        (by dsimp only [opXSpec]; omega), le_rfl⟩
  | _ => simp [opXSpec] at hok

private def opXSpecShape (o : AtomicPureOp) (s : BShape) : ℕ × BShape × Bool :=
  match s.flatten with
  | .flat B => let (ox, bo, ok) := opXSpec o B; (ox, .flat bo, ok)
  | _ =>
      match o with
      | .pbytesLen _ | .pu32OfNat | .pu32Eq | .bv256ToPbytes32 | .pbytesLit _ _ =>
          let (ox, bo, ok) := opXSpec o 0; (ox, .flat bo, ok)
      | _ => (0, .any, false)

private theorem opXSpecShape_sound {w N : ℕ} (hw : 64 ≤ w) (o : AtomicPureOp) (s : BShape)
    (x : (pqAtomicOps.dom o).denote) (hx : s.val N (pqAtomicOps.dom o) x)
    (hok : (opXSpecShape o s).2.2 = true) :
    (pqEMF w).opX o x ≤ (opXSpecShape o s).1 ∧
    (opXSpecShape o s).2.1.val N (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  have hfl := BShape.val_flatten hx
  rcases s.flatten_cases with hsf | ⟨B, hsf⟩
  · simp only [opXSpecShape, hsf] at hok ⊢
    cases o with
    | pbytesLen _ => exact ⟨by rw [pqEMF_opX_pbytesLen]; exact le_rfl, trivial⟩
    | pu32OfNat | bv256ToPbytes32 | pbytesLit _ _ => exact opXSpec_sound hw _ 0 x trivial hok
    | pu32Eq => exact opXSpec_sound hw .pu32Eq 0 x ⟨trivial, trivial⟩ hok
    | _ => simp at hok
  · simp only [opXSpecShape, hsf] at hok ⊢
    rw [hsf] at hfl; exact opXSpec_sound hw o B x hfl hok

end ValBytesAndOps

/-! ## §2. `queryX` & Answer Byte-Length Bounds for `pqECNatKemCca` / `pqECNatHkdfPrf` -/

section QueryXBounds

/-- Query arity (number of `Bytes` fields encoded into the oracle wire query) for `PTag`. -/
private def ptagArity : PTag → ℕ
  | .isCanonical | .x25519Base | .pow8 | .sigPkGen | .kemKeyGen | .hkdfDerive96 _ => 1
  | .x25519 | .kemEncaps | .kemDecaps => 2
  | .sigSign _ | .sigVerify _ => 3

private def chalQueryArity (C : ChallengerOracle) (chalAr : ℕ) :
    (pqAuthChalIface C).Tag → ℕ × Bool
  | .inl (.inl t) => (ptagArity t, true)
  | .inl (.inr _) => (0, false)
  | .inr _ => (chalAr, true)

private theorem encode_nat_le_12 {k : ℕ} (hk : k ≤ 12) : (BitCodec.encode k).length ≤ 12 := by
  refine (Computational.Proofs.WordRAM.DslBitCodecProofs.encode_nat_length_le k).trans ?_
  interval_cases k <;> decide

private theorem encode_bytes_add_le {n B : ℕ} {bs : List Bool} {a : Bytes}
    (hb : bs.length ≤ n) (ha : a.length ≤ B) :
    (bs ++ BitCodec.encode a).length ≤ n + 9 * B + 2 := by
  have := bytes_encode_length a; rw [List.length_append]; omega

private theorem ptag_enc_len_le (t : PTag) (B : ℕ) (x : t.dom.denote) (hx : ValBytesLe B t.dom x) :
    (BitCodec.encode (t.enc x)).length ≤ 9 * ptagArity t * B + 20 := by
  cases t with
  | isCanonical | x25519Base | pow8 | sigPkGen | kemKeyGen | hkdfDerive96 _ =>
      exact (encode_bytes_add_le (encode_nat_le_12 (by decide)) hx).trans (by dsimp [ptagArity]; omega)
  | x25519 | kemEncaps | kemDecaps =>
      exact (encode_bytes_add_le (encode_bytes_add_le (encode_nat_le_12 (by decide)) hx.1) hx.2).trans
        (by dsimp [ptagArity]; omega)
  | sigSign _ | sigVerify _ =>
      exact (encode_bytes_add_le (encode_bytes_add_le
        (encode_bytes_add_le (encode_nat_le_12 (by decide)) hx.1) hx.2.1) hx.2.2).trans
        (by dsimp [ptagArity]; omega)

private theorem pqECNat_of_bits_le {C : ChallengerOracle} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Br : PqIfaceAnsBridge (pqAuthChalIface C) W} {w : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (ser : PqIfaceQuerySer Br w) {g : (pqAuthChalIface C).Tag}
    {x : ((pqAuthChalIface C).dom g).denote} {K : ℕ}
    (hlen : (BitCodec.encode (Br.toQ g x)).length ≤ K) :
    (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl ser keyIndAnsCap).queryX g x ≤
      49 * K + 8927500 := by
  have := pqECNatReSamp_queryX_bits_le w hw0 (pqBaseSampFn w hw0) rfl ser keyIndAnsCap g x
  have := hWin.2; have : keyIndAnsCap = 2 ^ 17 := rfl; omega

private theorem encode_bv256_len (k : BitVec 256) : (BitCodec.encode (bv256ToVec32 k)).length = 256 := by
  rw [encode_bv256ToVec32]; exact List.length_ofFn

private theorem atomicSamp_valBytesLe {C : ChallengerOracle}
    (s : (pqAuthChalIface C).smp.Samp) (y : ((pqAuthChalIface C).smp.sTy s).denote) :
    ValBytesLe 0 ((pqAuthChalIface C).smp.sTy s) y := by
  cases s with | bool | index _ => trivial | base b => cases b <;> trivial

end QueryXBounds

/-! ## §3. Syntactic `XPoly` Decider & Soundness for `exprExtra` and `exactX` -/

section XPolyEngine

private structure XPoly where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  cn : ℕ
  deriving DecidableEq

private def XPoly.eval (p : XPoly) (M N : ℕ) : ℕ := p.c0 + p.c1 * M + p.c2 * M * M + p.cn * N
private def XPoly.zero : XPoly := ⟨0, 0, 0, 0⟩
private def XPoly.add (p q : XPoly) : XPoly := ⟨p.c0 + q.c0, p.c1 + q.c1, p.c2 + q.c2, p.cn + q.cn⟩
private def XPoly.maxP (p q : XPoly) : XPoly := ⟨max p.c0 q.c0, max p.c1 q.c1, max p.c2 q.c2, max p.cn q.cn⟩
private def XPoly.addC (k : ℕ) (p : XPoly) : XPoly := ⟨p.c0 + k, p.c1, p.c2, p.cn⟩
private def XPoly.mulM (p : XPoly) : XPoly := ⟨0, p.c0, p.c1, 0⟩
private def XPoly.leP (p q : XPoly) : Bool :=
  decide (p.c0 ≤ q.c0) && decide (p.c1 ≤ q.c1) && decide (p.c2 ≤ q.c2) && decide (p.cn ≤ q.cn)

private theorem XPoly.eval_zero (M N : ℕ) : XPoly.zero.eval M N = 0 := by simp [XPoly.eval, XPoly.zero]
private theorem XPoly.eval_add (p q : XPoly) (M N : ℕ) :
    (p.add q).eval M N = p.eval M N + q.eval M N := by simp only [XPoly.eval, XPoly.add]; ring
private theorem XPoly.eval_addC (k : ℕ) (p : XPoly) (M N : ℕ) :
    (p.addC k).eval M N = p.eval M N + k := by simp only [XPoly.eval, XPoly.addC]; ring

private theorem XPoly.eval_mono {p q : XPoly} (M N : ℕ)
    (h0 : p.c0 ≤ q.c0) (h1 : p.c1 ≤ q.c1) (h2 : p.c2 ≤ q.c2) (hn : p.cn ≤ q.cn) :
    p.eval M N ≤ q.eval M N := by
  simp only [XPoly.eval]
  have := Nat.mul_le_mul_right M h1
  have := Nat.mul_le_mul_right M (Nat.mul_le_mul_right M h2)
  have := Nat.mul_le_mul_right N hn; omega

private theorem XPoly.add_le {p q : XPoly} {a b M N : ℕ}
    (ha : a ≤ p.eval M N) (hb : b ≤ q.eval M N) : a + b ≤ (p.add q).eval M N :=
  (Nat.add_le_add ha hb).trans_eq (XPoly.eval_add p q M N).symm

private theorem XPoly.add_max_l {p q r : XPoly} {a b M N : ℕ}
    (ha : a ≤ p.eval M N) (hb : b ≤ q.eval M N) : a + b ≤ (p.add (q.maxP r)).eval M N :=
  XPoly.add_le ha (hb.trans (XPoly.eval_mono M N (le_max_left _ _) (le_max_left _ _)
    (le_max_left _ _) (le_max_left _ _)))

private theorem XPoly.add_max_r {p q r : XPoly} {a b M N : ℕ}
    (ha : a ≤ p.eval M N) (hb : b ≤ r.eval M N) : a + b ≤ (p.add (q.maxP r)).eval M N :=
  XPoly.add_le ha (hb.trans (XPoly.eval_mono M N (le_max_right _ _) (le_max_right _ _)
    (le_max_right _ _) (le_max_right _ _)))

private theorem XPoly.eval_mulM (p : XPoly) (hp2 : p.c2 = 0) (hpn : p.cn = 0) (M N : ℕ) :
    M * p.eval M N = p.mulM.eval M N := by simp only [XPoly.eval, XPoly.mulM, hp2, hpn]; ring

private theorem XPoly.eval_le_of_leP {p q : XPoly} (h : p.leP q = true) (M N : ℕ) :
    p.eval M N ≤ q.eval M N := by
  simp only [XPoly.leP, Bool.and_eq_true, decide_eq_true_eq] at h
  exact XPoly.eval_mono M N h.1.1.1 h.1.1.2 h.1.2 h.2

private theorem nat_sSup_le {S : Set ℕ} {B : ℕ} (h : ∀ v ∈ S, v ≤ B) : sSup S ≤ B := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]; exact Nat.zero_le B

private theorem list_sum_map_le {α : Type} {C : ℕ} (f : α → ℕ) :
    ∀ l : List α, (∀ x ∈ l, f x ≤ C) → (l.map f).sum ≤ l.length * C
  | [], _ => by simp
  | a :: t, h => by
      have := h a List.mem_cons_self
      have := list_sum_map_le f t fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem loopX_mulM_le {α : Type} {K M N : ℕ} {xs : List α} {f : α → ℕ} {p : XPoly}
    (hKM : K ≤ M) (hp2 : p.c2 = 0) (hpn : p.cn = 0) (hf : ∀ x ∈ xs, f x ≤ p.eval M N) :
    loopX K xs f ≤ p.mulM.eval M N := by
  rw [← XPoly.eval_mulM p hp2 hpn M N]
  exact (list_sum_map_le f (xs.take K) fun x hx => hf x (List.mem_of_mem_take hx)).trans
    (Nat.mul_le_mul_right _ (Nat.le_trans (List.length_take_le K xs) hKM))

private theorem foldrX_sound {α β : Type} {P : β → Prop} {C : ℕ}
    (f : α → β → β) (g : α → β → ℕ) :
    ∀ (xs : List α) (z : β),
      P z → (∀ x ∈ xs, ∀ acc, P acc → P (f x acc) ∧ g x acc ≤ C) →
      P (xs.foldr f z) ∧ foldrX f g xs z ≤ xs.length * C
  | [], z, hz, _ => ⟨hz, by simp [foldrX]⟩
  | x :: xs, z, hz, hstep => by
      obtain ⟨hPxs, hXxs⟩ := foldrX_sound f g xs z hz
        fun a ha => hstep a (List.mem_cons_of_mem _ ha)
      obtain ⟨hPx, hGx⟩ := hstep x List.mem_cons_self (xs.foldr f z) hPxs
      exact ⟨hPx, by simp only [foldrX, List.length_cons, Nat.add_mul, Nat.one_mul]; omega⟩

private def exprXPoly : List BShape → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
    Expr pqAtomicOps Γ t → XPoly × BShape × Bool
  | envS, _, _, .var v => (.zero, envS.getD (varIdx v) .any, true)
  | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _
  | _, _, _, .none | _, _, _, .nil => (.zero, .flat 0, true)
  | envS, _, _, .add a b | envS, _, _, .sub a b | envS, _, _, .lt a b
  | envS, _, _, .eqN a b | envS, _, _, .and a b =>
      let (pa, _, oka) := exprXPoly envS a; let (pb, _, okb) := exprXPoly envS b
      (pa.add pb, .flat 0, oka && okb)
  | envS, _, _, .mulK _ a | envS, _, _, .divK _ a | envS, _, _, .modK _ a
  | envS, _, _, .not a | envS, _, _, .len a | envS, _, _, .tconst a =>
      let (pa, _, oka) := exprXPoly envS a; (pa, .flat 0, oka)
  | envS, _, _, .ite c a b =>
      let (pc, _, okc) := exprXPoly envS c
      let (pa, ba, oka) := exprXPoly envS a; let (pb, bb, okb) := exprXPoly envS b
      (pc.add (pa.maxP pb), ba.join bb, okc && oka && okb)
  | envS, _, _, .pair a b =>
      let (pa, ba, oka) := exprXPoly envS a; let (pb, bb, okb) := exprXPoly envS b
      (pa.add pb, ba.mkPair bb, oka && okb)
  | envS, _, _, .fst a => let (pa, ba, oka) := exprXPoly envS a; (pa, ba.fst, oka)
  | envS, _, _, .snd a => let (pa, ba, oka) := exprXPoly envS a; (pa, ba.snd, oka)
  | envS, _, _, .inl a | envS, _, _, .inr a | envS, _, _, .some a =>
      let (pa, ba, oka) := exprXPoly envS a; (pa, ba.flatten, oka)
  | envS, _, _, .caseOpt e n s =>
      let (pe, be, oke) := exprXPoly envS e
      let (pn, bn, okn) := exprXPoly envS n
      let (ps, bs, oks) := exprXPoly (be.flatten :: envS) s
      (pe.add (pn.maxP ps), bn.join bs, oke && okn && oks)
  | envS, _, _, .caseSum e l r =>
      let (pe, be, oke) := exprXPoly envS e
      let (pl, bl, okl) := exprXPoly (be.flatten :: envS) l
      let (pr, br, okr) := exprXPoly (be.flatten :: envS) r
      (pe.add (pl.maxP pr), bl.join br, oke && okl && okr)
  | envS, _, _, .letE x b =>
      let (px, bx, okx) := exprXPoly envS x; let (pb, bb, okb) := exprXPoly (bx :: envS) b
      (px.add pb, bb, okx && okb)
  | envS, _, _, .op o a =>
      let (pa, ba, oka) := exprXPoly envS a; let (ox, bo, oko) := opXSpecShape o ba
      (pa.addC ox, bo, oka && oko)
  | envS, _, _, .cons x l | envS, _, _, .appendL _ x l =>
      let (px, bx, okx) := exprXPoly envS x; let (pl, bl, okl) := exprXPoly envS l
      (px.add pl, bx.flatten.join bl.flatten, okx && okl)
  | envS, _, _, .take n l =>
      let (pn, _, okn) := exprXPoly envS n; let (pl, bl, okl) := exprXPoly envS l
      (pn.add pl, bl.flatten, okn && okl)
  | envS, _, _, .findB _ l q =>
      let (pl, bl, okl) := exprXPoly envS l
      let (pq, _, okq) := exprXPoly (bl.flatten :: envS) q
      (pl.add pq.mulM, bl.flatten, okl && okq && decide (pq.c2 == 0) && decide (pq.cn == 0))
  | envS, _, _, .anyB _ l q =>
      let (pl, bl, okl) := exprXPoly envS l
      let (pq, _, okq) := exprXPoly (bl.flatten :: envS) q
      (pl.add pq.mulM, .flat 0, okl && okq && decide (pq.c2 == 0) && decide (pq.cn == 0))
  | envS, _, _, .mapB _ l f =>
      let (pl, bl, okl) := exprXPoly envS l
      let (pf, bf, okf) := exprXPoly (bl.flatten :: envS) f
      (pl.add pf.mulM, bf.flatten, okl && okf && decide (pf.c2 == 0) && decide (pf.cn == 0))
  | envS, _, _, .foldrB _ l z f =>
      let (pl, bl, okl) := exprXPoly envS l; let (pz, bz, okz) := exprXPoly envS z
      let bInv := (bz.flatten.join bl.flatten).flatMax 14563
      let (pf, bf, okf) := exprXPoly (bl.flatten :: bInv :: envS) f
      ((pl.add pz).add pf.mulM, bInv,
        okl && okz && okf && bf.le bInv && decide (pf.c2 == 0) && decide (pf.cn == 0))
  | _, _, _, .tget _ _ | _, _, _, .tset _ _ _ => (.zero, .any, false)

private theorem exprXPoly_sound {w : ℕ} (hw : 64 ≤ w) (M N : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (envS : List BShape) (ρ : Env Γ),
      EnvShapeLe N envS ρ → exprLoopLe M e → (exprXPoly envS e).2.2 = true →
      exprExtra (pqEMF w) e ρ ≤ (exprXPoly envS e).1.eval M N ∧
      (exprXPoly envS e).2.1.val N t (e.eval ρ) := by
  intro Γ t e; induction e with
  | var v =>
      intro envS ρ hρ _ _
      simpa [exprXPoly, exprExtra, XPoly.eval_zero, Expr.eval] using envShapeLe_get v hρ
  | unit | bool _ | nat _ | none | nil =>
      intro _ _ _ _ _; simp [exprXPoly, exprExtra, XPoly.eval_zero, Expr.eval, BShape.val, ValBytesLe]
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      exact ⟨XPoly.add_le (iha envS ρ hρ hL.1 hok.1).1 (ihb envS ρ hρ hL.2 hok.2).1, trivial⟩
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | len _ iha | tconst _ iha =>
      intro envS ρ hρ hL hok; simp only [exprXPoly] at hok ⊢; exact ⟨(iha envS ρ hρ hL hok).1, trivial⟩
  | ite c _ _ ihc iha ihb =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      have hXc := (ihc envS ρ hρ hL.1 hok.1.1).1
      obtain ⟨hXa, hVa⟩ := iha envS ρ hρ hL.2.1 hok.1.2
      obtain ⟨hXb, hVb⟩ := ihb envS ρ hρ hL.2.2 hok.2
      simp only [exprExtra, Expr.eval]
      refine ⟨XPoly.add_le hXc (max_le
        (hXa.trans (XPoly.eval_mono M N (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _)))
        (hXb.trans (XPoly.eval_mono M N (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)))), ?_⟩
      cases c.eval ρ <;> exact BShape.val_join (by first | exact .inl hVa | exact .inr hVb)
  | pair _ _ iha ihb =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXa, hVa⟩ := iha envS ρ hρ hL.1 hok.1; obtain ⟨hXb, hVb⟩ := ihb envS ρ hρ hL.2 hok.2
      exact ⟨XPoly.add_le hXa hXb, BShape.val_mkPair hVa hVb⟩
  | fst _ iha =>
      intro envS ρ hρ hL hok; simp only [exprXPoly] at hok ⊢
      obtain ⟨hXa, hVa⟩ := iha envS ρ hρ hL hok; exact ⟨hXa, BShape.val_fst hVa⟩
  | snd _ iha =>
      intro envS ρ hρ hL hok; simp only [exprXPoly] at hok ⊢
      obtain ⟨hXa, hVa⟩ := iha envS ρ hρ hL hok; exact ⟨hXa, BShape.val_snd hVa⟩
  | inl _ iha | inr _ iha | some _ iha =>
      intro envS ρ hρ hL hok; simp only [exprXPoly] at hok ⊢
      obtain ⟨hXa, hVa⟩ := iha envS ρ hρ hL hok; exact ⟨hXa, BShape.val_flatten_wrap hVa fun _ h => h⟩
  | caseOpt e _ _ ihe ihn ihs =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := ihe envS ρ hρ hL.1 hok.1.1
      obtain ⟨hXn, hVn⟩ := ihn envS ρ hρ hL.2.1 hok.1.2
      simp only [exprExtra, Expr.eval]
      cases he : e.eval ρ with
      | none => exact ⟨XPoly.add_max_l hXe hXn, BShape.val_join (.inl hVn)⟩
      | some v =>
          rw [he] at hVe
          obtain ⟨hXs, hVs⟩ := ihs (_ :: envS) (.cons v ρ) ⟨BShape.val_opt_some hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨XPoly.add_max_r hXe hXs, BShape.val_join (.inr hVs)⟩
  | caseSum e _ _ ihe ihl ihr =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := ihe envS ρ hρ hL.1 hok.1.1
      simp only [exprExtra, Expr.eval]
      cases he : e.eval ρ with
      | inl a =>
          rw [he] at hVe
          obtain ⟨hXl, hVl⟩ := ihl (_ :: envS) (.cons a ρ) ⟨BShape.val_sum_inl hVe, hρ⟩ hL.2.1 hok.1.2
          exact ⟨XPoly.add_max_l hXe hXl, BShape.val_join (.inl hVl)⟩
      | inr b =>
          rw [he] at hVe
          obtain ⟨hXr, hVr⟩ := ihr (_ :: envS) (.cons b ρ) ⟨BShape.val_sum_inr hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨XPoly.add_max_r hXe hXr, BShape.val_join (.inr hVr)⟩
  | letE x _ ihx ihb =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXx, hVx⟩ := ihx envS ρ hρ hL.1 hok.1
      obtain ⟨hXb, hVb⟩ := ihb (_ :: envS) (.cons (x.eval ρ) ρ) ⟨hVx, hρ⟩ hL.2 hok.2
      exact ⟨XPoly.add_le hXx hXb, hVb⟩
  | op o a iha =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXa, hVa⟩ := iha envS ρ hρ hL hok.1
      obtain ⟨hXo, hVo⟩ := opXSpecShape_sound hw o _ (a.eval ρ) hVa hok.2
      exact ⟨by simp only [exprExtra, XPoly.eval_addC]; exact Nat.add_le_add hXa hXo, hVo⟩
  | cons _ _ ihx ihl =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXx, hVx⟩ := ihx envS ρ hρ hL.1 hok.1; obtain ⟨hXl, hVl⟩ := ihl envS ρ hρ hL.2 hok.2
      refine ⟨XPoly.add_le hXx hXl, BShape.val_list_join fun y hy => ?_⟩
      exact (List.mem_cons.mp hy).elim (fun h => .inl (h ▸ BShape.val_flatten hVx))
        (fun h => .inr (BShape.val_list_mem hVl h))
  | take _ _ ihn ihl =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXl, hVl⟩ := ihl envS ρ hρ hL.2 hok.2
      exact ⟨XPoly.add_le (ihn envS ρ hρ hL.1 hok.1).1 hXl, BShape.val_flatten (BShape.val_take_direct hVl)⟩
  | appendL _ _ _ iha ihb =>
      intro envS ρ hρ hL hok; simp only [exprXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXa, hVa⟩ := iha envS ρ hρ hL.2.1 hok.1; obtain ⟨hXb, hVb⟩ := ihb envS ρ hρ hL.2.2 hok.2
      refine ⟨XPoly.add_le hXa hXb, BShape.val_take_direct (BShape.val_list_join fun y hy => ?_)⟩
      exact (List.mem_append.mp hy).elim (fun h => .inl (BShape.val_list_mem hVa h))
        (fun h => .inr (BShape.val_list_mem hVb h))
  | findB K l q ihl ihq =>
      intro envS ρ hρ hL hok
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := ihl envS ρ hρ hL.2.1 hok.1.1.1
      have hLoop := loopX_mulM_le hL.1 hok.1.2 hok.2 fun x hx =>
        (ihq (_ :: envS) (.cons x ρ) ⟨BShape.val_list_mem hVl hx, hρ⟩ hL.2.2 hok.1.1.2).1
      refine ⟨XPoly.add_le hXl hLoop, ?_⟩; simp only [Expr.eval]
      cases hf : ((l.eval ρ).take K).find? fun x => q.eval (.cons x ρ) with
      | none => exact BShape.val_flatten_wrap (u := .opt _) (y := none) hVl fun _ _ => trivial
      | some x =>
          exact BShape.val_flatten_wrap (u := .opt _) (y := some x) hVl fun _ hl =>
            hl x (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | anyB _ _ _ ihl ihq =>
      intro envS ρ hρ hL hok
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := ihl envS ρ hρ hL.2.1 hok.1.1.1
      have hLoop := loopX_mulM_le hL.1 hok.1.2 hok.2 fun x hx =>
        (ihq (_ :: envS) (.cons x ρ) ⟨BShape.val_list_mem hVl hx, hρ⟩ hL.2.2 hok.1.1.2).1
      exact ⟨XPoly.add_le hXl hLoop, trivial⟩
  | mapB _ _ _ ihl ihf =>
      intro envS ρ hρ hL hok
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := ihl envS ρ hρ hL.2.1 hok.1.1.1
      have hSub := fun x hx => ihf (_ :: envS) (.cons x ρ) ⟨BShape.val_list_mem hVl hx, hρ⟩ hL.2.2 hok.1.1.2
      exact ⟨XPoly.add_le hXl (loopX_mulM_le hL.1 hok.1.2 hok.2 fun x hx => (hSub x hx).1),
        BShape.val_map fun x hx => (hSub x (List.mem_of_mem_take hx)).2⟩
  | foldrB K l z f ihl ihz ihf =>
      intro envS ρ hρ hL hok
      simp only [exprXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXl, hVl⟩ := ihl envS ρ hρ hL.2.1 hok.1.1.1.1.1
      obtain ⟨hXz, hVz⟩ := ihz envS ρ hρ hL.2.2.1 hok.1.1.1.1.2
      set bInv := ((exprXPoly envS z).2.1.flatten.join (exprXPoly envS l).2.1.flatten).flatMax 14563
      obtain ⟨hPf, hXf⟩ := foldrX_sound (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprExtra (pqEMF w) f (.cons x (.cons acc ρ)))
        ((l.eval ρ).take K) (z.eval ρ)
        (BShape.val_flatMax (BShape.val_join (.inl (BShape.val_flatten hVz)))) fun x hx acc hacc => by
          obtain ⟨hXf, hVf⟩ := ihf ((exprXPoly envS l).2.1.flatten :: bInv :: envS)
            (.cons x (.cons acc ρ)) ⟨BShape.val_list_mem hVl (List.mem_of_mem_take hx), hacc, hρ⟩
            hL.2.2.2 hok.1.1.1.2
          exact ⟨BShape.val_of_le hok.1.1.2 hVf, hXf⟩
      refine ⟨XPoly.add_le (XPoly.add_le hXl hXz) ?_, hPf⟩
      rw [← XPoly.eval_mulM _ hok.1.2 hok.2 M N]
      exact hXf.trans (Nat.mul_le_mul_right _ (Nat.le_trans (List.length_take_le K _) hL.1))
  | tget _ _ | tset _ _ _ => intro _ _ _ _ hok; simp [exprXPoly] at hok

private structure QueryXCtx {C : ChallengerOracle} (f : SampFn (pqAuthChalIface C))
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    (EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f))
    (A : AnsPred (reSampI (pqAuthChalIface C) f)) : Prop where
  sampX : ∀ s x, EC.sampX s x = 6
  queryFlat : ∀ g B x, ValBytesLe B ((pqAuthChalIface C).dom g) x →
    (qArity g).2 = true → EC.queryX g x ≤ 441 * (qArity g).1 * B + 9000000
  querySig : ∀ m B1 B2 N (a b c : Bytes), a.length ≤ B1 → b.length ≤ B2 →
    (BitCodec.encode c).length ≤ N →
    EC.queryX (.inl (.inl (.sigVerify m))) (a, (b, c)) ≤ 441 * (B1 + B2) + 9000000 + 49 * N
  queryHkdf : ∀ m N (x : Bytes), (BitCodec.encode x).length ≤ N →
    EC.queryX (.inl (.inl (.hkdfDerive96 m))) x ≤ 9000000 + 49 * N
  ansVal : ∀ g x y, (qArity g).2 = true → A g x y → ValBytesLe 14563 ((pqAuthChalIface C).cod g) y
  aritySig : ∀ m, (qArity (.inl (.inl (.sigVerify m)))).2 = true
  arityHkdf : ∀ m, (qArity (.inl (.inl (.hkdfDerive96 m)))).2 = true

private theorem mkQueryXCtx {C : ChallengerOracle} {cAr : ℕ} {ιW : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {Br : PqIfaceAnsBridge (pqAuthChalIface C) W} {w : ℕ} (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (ser : PqIfaceQuerySer Br w) {A : AnsPred (reSampI (pqAuthChalIface C) (pqBaseSampFn w hw0))}
    (hPtag : ∀ t x, (BitCodec.encode (Br.toQ (.inl (.inl t)) x)).length =
      (BitCodec.encode (t.enc x)).length + 1)
    (hChal : ∀ c B x, ValBytesLe B ((pqAuthChalIface C).dom (.inr c)) x →
      (BitCodec.encode (Br.toQ (.inr c) x)).length ≤ 9 * cAr * B + 1040)
    (hAns : ∀ g x y, (chalQueryArity C cAr g).2 = true → A g x y →
      ValBytesLe 14563 ((pqAuthChalIface C).cod g) y) :
    QueryXCtx (pqBaseSampFn w hw0) (chalQueryArity C cAr)
      (pqECNatReSamp w hw0 (pqBaseSampFn w hw0) rfl ser keyIndAnsCap) A where
  sampX := pqECNatReSamp_sampX w hw0 (pqBaseSampFn w hw0) rfl ser keyIndAnsCap
  queryFlat g B x hx hok := by
    rcases g with (t | _) | c
    · have hp := ptag_enc_len_le t B x hx
      have hqx := pqECNat_of_bits_le hWin hw0 ser (K := 9 * ptagArity t * B + 21)
        (by rw [hPtag]; exact Nat.add_le_add_right hp 1)
      have : 49 * (9 * ptagArity t * B + 21) = 441 * ptagArity t * B + 1029 := by ring
      dsimp only [chalQueryArity]; omega
    · simp [chalQueryArity] at hok
    · have hqx := pqECNat_of_bits_le hWin hw0 ser (hChal c B x hx)
      have : 49 * (9 * cAr * B + 1040) = 441 * cAr * B + 50960 := by ring
      exact hqx.trans (by dsimp only [chalQueryArity]; omega)
  querySig m B1 B2 N a b c ha hb hc := by
    have h1 := encode_bytes_add_le (encode_bytes_add_le (encode_nat_le_12 (k := 6) (by decide)) ha) hb
    have hlen : (BitCodec.encode (Br.toQ (.inl (.inl (.sigVerify m))) (a, (b, c)))).length ≤
        9 * B1 + 9 * B2 + 17 + N := by
      rw [hPtag]
      change ((BitCodec.encode (6 : ℕ) ++ BitCodec.encode a ++ BitCodec.encode b) ++ BitCodec.encode c).length + 1 ≤ _
      rw [List.length_append]; omega
    exact (pqECNat_of_bits_le hWin hw0 ser hlen).trans (by omega)
  queryHkdf m N x hx := by
    have h0 := encode_nat_le_12 (k := 10) (by decide)
    have hlen : (BitCodec.encode (Br.toQ (.inl (.inl (.hkdfDerive96 m))) x)).length ≤ 13 + N := by
      rw [hPtag]
      change (BitCodec.encode (10 : ℕ) ++ BitCodec.encode x).length + 1 ≤ _
      rw [List.length_append]; omega
    exact (pqECNat_of_bits_le hWin hw0 ser hlen).trans (by omega)
  ansVal := hAns
  aritySig _ := rfl
  arityHkdf _ := rfl

private theorem queryXCtx_kemCca {w : ℕ} (hWin : RAMWordWindow w) :
    let hw0 : 0 < w := by have := hWin.1; omega
    QueryXCtx (pqBaseSampFn w hw0) (chalQueryArity kemCcaOracle 1)
      (pqECNatKemCca w hw0 keyIndAnsCap) (hndlKemCcaNativeAns keyIndAnsCap) :=
  mkQueryXCtx hWin _ (pqKemCcaQuerySer _) (fun _ _ => List.length_cons)
    (fun ⟨⟩ B x hx => by
      let bs : Bytes := x; have := bytes_encode_length bs; have : bs.length ≤ B := hx
      change (true :: BitCodec.encode bs).length ≤ _; simp only [List.length_cons]; omega)
    fun g _ y hok h => by
      have hb := kemCcaAnsByteBound_of_native h
      rcases g with (t | _) | ⟨⟩
      · cases t with
        | kemEncaps => rcases y with _ | ⟨_, _⟩ <;> [trivial; exact hb]
        | kemDecaps => rcases y with _ | _ <;> [trivial; exact hb]
        | isCanonical | sigVerify _ => trivial
        | _ => exact hb
      · simp [chalQueryArity] at hok
      · rcases y with _ | _ <;> [trivial; exact hb]

private theorem queryXCtx_hkdfPrf {w : ℕ} (hWin : RAMWordWindow w) :
    let hw0 : 0 < w := by have := hWin.1; omega
    QueryXCtx (pqBaseSampFn w hw0) (chalQueryArity hkdfPrfOracle 0)
      (pqECNatHkdfPrf w hw0 keyIndAnsCap) (hndlHkdfPrfNativeAns keyIndAnsCap) :=
  mkQueryXCtx hWin _ (pqHkdfPrfQuerySer _) (fun _ _ => List.length_cons)
    (fun c _ x _ => by
      cases c with
      | false =>
          rcases (x : BitVec 256 × BitVec 256 × BitVec 256) with ⟨d1, d2, d3⟩
          have h0 := encode_nat_le_12 (k := 0) (by decide)
          change (true :: (((BitCodec.encode (0 : ℕ) ++ BitCodec.encode (bv256ToVec32 d1)) ++
            BitCodec.encode (bv256ToVec32 d2)) ++ BitCodec.encode (bv256ToVec32 d3))).length ≤ _
          simp only [List.length_cons, List.length_append, encode_bv256_len]
          generalize (BitCodec.encode (0 : ℕ)).length = l0 at h0 ⊢; omega
      | true =>
          rcases (x : BitVec 256 × BitVec 256 × BitVec 256 × BitVec 256) with ⟨d1, d2, d3, d4⟩
          have h1 := encode_nat_le_12 (k := 1) (by decide)
          change (true :: ((((BitCodec.encode (1 : ℕ) ++ BitCodec.encode (bv256ToVec32 d1)) ++
            BitCodec.encode (bv256ToVec32 d2)) ++ BitCodec.encode (bv256ToVec32 d3)) ++
            BitCodec.encode (bv256ToVec32 d4))).length ≤ _
          simp only [List.length_cons, List.length_append, encode_bv256_len]
          generalize (BitCodec.encode (1 : ℕ)).length = l1 at h1 ⊢; omega)
    fun g _ y hok h => by
      have hb := hkdfPrfAnsByteBound_of_native h
      rcases g with (t | _) | c
      · cases t with
        | kemEncaps => rcases y with _ | ⟨_, _⟩ <;> [trivial; exact hb]
        | kemDecaps => rcases y with _ | _ <;> [trivial; exact hb]
        | isCanonical | sigVerify _ => trivial
        | _ => exact hb
      · simp [chalQueryArity] at hok
      · cases c <;> exact hb

private def queryXPolySpec {C : ChallengerOracle}
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool) (g : (pqAuthChalIface C).Tag)
    (be : BShape) : XPoly × Bool :=
  match be.flatten with
  | .flat B => let (ar, okg) := qArity g; (⟨441 * ar * B + 9000000, 0, 0, 0⟩, okg)
  | _ =>
      match g, be with
      | .inl (.inl (.sigVerify _)), .pair (.flat B1) (.pair (.flat B2) .sig) =>
          (⟨441 * (B1 + B2) + 9000000, 0, 0, 49⟩, true)
      | .inl (.inl (.hkdfDerive96 _)), .sig => (⟨9000000, 0, 0, 49⟩, true)
      | _, _ => (.zero, false)

private theorem queryXPolySpec_sound {C : ChallengerOracle} {f : SampFn (pqAuthChalIface C)}
    (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)}
    (ctx : QueryXCtx f qArity EC A) (M N : ℕ) (g : (pqAuthChalIface C).Tag) (be : BShape)
    (x : Ty.denote ((pqAuthChalIface C).dom g)) (hx : be.val N ((pqAuthChalIface C).dom g) x)
    (hok : (queryXPolySpec qArity g be).2 = true) :
    EC.queryX g x ≤ (queryXPolySpec qArity g be).1.eval M N ∧ (qArity g).2 = true := by
  dsimp only [queryXPolySpec] at hok ⊢
  rcases be.flatten_cases with hfl | ⟨B, hfl⟩
  · simp only [hfl] at hok ⊢
    split at hok <;> simp_all only [XPoly.eval, Nat.zero_mul, Nat.add_zero, Bool.false_eq_true]
    · exact ⟨ctx.querySig _ _ _ N x.1 x.2.1 x.2.2 hx.1 hx.2.1 hx.2.2, ctx.aritySig _⟩
    · exact ⟨ctx.queryHkdf _ N x hx, ctx.arityHkdf _⟩
  · simp only [hfl] at hok ⊢
    have hx' := BShape.val_flatten hx; rw [hfl] at hx'
    simp only [XPoly.eval, Nat.zero_mul, Nat.add_zero]
    exact ⟨ctx.queryFlat g B x hx' hok, hok⟩

private def compXPoly {C : ChallengerOracle} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool) :
    List BShape → {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → XPoly × BShape × Bool
  | envS, _, _, .ret e => exprXPoly envS e
  | envS, _, _, .bind c k =>
      let (pc, bc, okc) := compXPoly qArity envS c
      let (pk, bk, okk) := compXPoly qArity (bc :: envS) k
      (pc.add pk, bk, okc && okk)
  | envS, _, _, .ite b c d =>
      let (pb, _, okb) := exprXPoly envS b
      let (pc, bc, okc) := compXPoly qArity envS c; let (pd, bd, okd) := compXPoly qArity envS d
      (pb.add (pc.maxP pd), bc.join bd, okb && okc && okd)
  | envS, _, _, .caseOpt e n s =>
      let (pe, be, oke) := exprXPoly envS e
      let (pn, bn, okn) := compXPoly qArity envS n
      let (ps, bs, oks) := compXPoly qArity (be.flatten :: envS) s
      (pe.add (pn.maxP ps), bn.join bs, oke && okn && oks)
  | envS, _, _, .caseSum e l r =>
      let (pe, be, oke) := exprXPoly envS e
      let (pl, bl, okl) := compXPoly qArity (be.flatten :: envS) l
      let (pr, br, okr) := compXPoly qArity (be.flatten :: envS) r
      (pe.add (pl.maxP pr), bl.join br, oke && okl && okr)
  | envS, _, _, .sample _ e => let (pe, _, oke) := exprXPoly envS e; (pe.addC 6, .flat 0, oke)
  | envS, _, _, .query g e =>
      let (pe, be, oke) := exprXPoly envS e; let (pq, okq) := queryXPolySpec qArity g be
      (pe.add pq, .flat 14563, oke && okq)
  | envS, _, _, .iter _ e body =>
      let (pe, be, oke) := exprXPoly envS e; let bInv := be.flatten.flatMax 14563
      let (pb, bb, okb) := compXPoly qArity (bInv :: envS) body
      (pe.add pb.mulM, bInv, oke && okb && bb.le bInv && decide (pb.c2 == 0) && decide (pb.cn == 0))
  | _, _, _, .findM _ _ _ | _, _, _, .anyM _ _ _ | _, _, _, .mapM _ _ _
  | _, _, _, .consumeFirstM _ _ _ _ | _, _, _, .foldM _ _ _ _ => (.zero, .any, false)

private theorem compXPoly_sound {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    {f : SampFn (pqAuthChalIface C)} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)} (ctx : QueryXCtx f qArity EC A) (M N : ℕ) :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
      (cm : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (envS : List BShape) (ρ : Env Γ),
      EnvShapeLe N envS ρ → compLoopLe M cm → (compXPoly qArity envS cm).2.2 = true →
      exactX A (pqEMF w) EC (reSampC f cm) ρ ≤ (compXPoly qArity envS cm).1.eval M N ∧
      ∀ v ∈ gsupp (reSampI (pqAuthChalIface C) f) A (wireEval (reSampC f cm) ρ),
        (compXPoly qArity envS cm).2.1.val N t v := by
  intro Γ t cm; induction cm with
  | ret e =>
      intro envS ρ hρ hL hok
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL hok
      exact ⟨hXe, fun v hv => mem_gsupp_pure hv ▸ hVe⟩
  | bind c _ ihc ihk =>
      intro envS ρ hρ hL hok; simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXc, hVc⟩ := ihc envS ρ hρ hL.1 hok.1
      have hK := fun x (hx : x ∈ gsupp _ A (wireEval (reSampC f c) ρ)) =>
        ihk (_ :: envS) (.cons x ρ) ⟨hVc x hx, hρ⟩ hL.2 hok.2
      simp only [reSampC, exactX]
      exact ⟨XPoly.add_le hXc (nat_sSup_le fun _ ⟨x, hx, heq⟩ => heq ▸ (hK x hx).1),
        fun v hv => let ⟨x, hx, hvk⟩ := mem_gsupp_bind hv; (hK x hx).2 v hvk⟩
  | ite b _ _ ihc ihd =>
      intro envS ρ hρ hL hok; simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      have hXb := (exprXPoly_sound hw M N b envS ρ hρ hL.1 hok.1.1).1
      simp only [reSampC, exactX, wireEval]
      cases b.eval ρ with
      | true =>
          obtain ⟨hXc, hVc⟩ := ihc envS ρ hρ hL.2.1 hok.1.2
          exact ⟨by simpa using XPoly.add_max_l hXb hXc, fun v hv => BShape.val_join (.inl (hVc v hv))⟩
      | false =>
          obtain ⟨hXd, hVd⟩ := ihd envS ρ hρ hL.2.2 hok.2
          exact ⟨by simpa using XPoly.add_max_r hXb hXd, fun v hv => BShape.val_join (.inr (hVd v hv))⟩
  | caseOpt e _ _ ihn ihs =>
      intro envS ρ hρ hL hok; simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.1 hok.1.1
      simp only [reSampC, exactX, wireEval]
      cases he : e.eval ρ with
      | none =>
          obtain ⟨hXn, hVn⟩ := ihn envS ρ hρ hL.2.1 hok.1.2
          exact ⟨XPoly.add_max_l hXe hXn, fun v hv => BShape.val_join (.inl (hVn v hv))⟩
      | some x =>
          rw [he] at hVe
          obtain ⟨hXs, hVs⟩ := ihs (_ :: envS) (.cons x ρ) ⟨BShape.val_opt_some hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨XPoly.add_max_r hXe hXs, fun v hv => BShape.val_join (.inr (hVs v hv))⟩
  | caseSum e _ _ ihl ihr =>
      intro envS ρ hρ hL hok; simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.1 hok.1.1
      simp only [reSampC, exactX, wireEval]
      cases he : e.eval ρ with
      | inl x =>
          rw [he] at hVe
          obtain ⟨hXl, hVl⟩ := ihl (_ :: envS) (.cons x ρ) ⟨BShape.val_sum_inl hVe, hρ⟩ hL.2.1 hok.1.2
          exact ⟨XPoly.add_max_l hXe hXl, fun v hv => BShape.val_join (.inl (hVl v hv))⟩
      | inr y =>
          rw [he] at hVe
          obtain ⟨hXr, hVr⟩ := ihr (_ :: envS) (.cons y ρ) ⟨BShape.val_sum_inr hVe, hρ⟩ hL.2.2 hok.2
          exact ⟨XPoly.add_max_r hXe hXr, fun v hv => BShape.val_join (.inr (hVr v hv))⟩
  | sample s e =>
      intro envS ρ hρ hL hok; simp only [compXPoly] at hok ⊢
      have hXe := (exprXPoly_sound hw M N e envS ρ hρ hL hok).1
      simp only [reSampC, exactX, XPoly.eval_addC]
      exact ⟨ctx.sampX s (e.eval ρ) ▸ Nat.add_le_add_right hXe 6, fun v _ => atomicSamp_valBytesLe s v⟩
  | query g e =>
      intro envS ρ hρ hL hok; simp only [compXPoly, Bool.and_eq_true] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL hok.1
      obtain ⟨hqx, har⟩ := queryXPolySpec_sound qArity ctx M N g _ (e.eval ρ) hVe hok.2
      exact ⟨by simp only [reSampC, exactX]; exact XPoly.add_le hXe hqx,
        fun v hv => ctx.ansVal g (e.eval ρ) v har (gsupp_query_inr_subset A g (e.eval ρ) hv)⟩
  | iter n e body ihb =>
      intro envS ρ hρ hL hok
      simp only [compXPoly, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok ⊢
      obtain ⟨hXe, hVe⟩ := exprXPoly_sound hw M N e envS ρ hρ hL.2.1 hok.1.1.1.1
      set bInv := (exprXPoly envS e).2.1.flatten.flatMax 14563
      have hIterInv : ∀ k a, a ∈ gsupp (reSampI (pqAuthChalIface C) f) A
          (_root_.ReductionDsl.iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)) →
          bInv.val N _ a := by
        intro k; induction k with
        | zero => exact fun a ha => mem_gsupp_pure ha ▸ BShape.val_flatMax (BShape.val_flatten hVe)
        | succ k ih =>
            intro a ha; rw [iterM_succ_right] at ha; obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind ha
            exact BShape.val_of_le hok.1.1.2
              ((ihb (bInv :: envS) (.cons a0 ρ) ⟨ih a0 ha0, hρ⟩ hL.2.2 hok.1.1.1.2).2 a ha1)
      have hSup : sSup {v | ∃ k < n, ∃ a ∈ gsupp (reSampI (pqAuthChalIface C) f) A
          (_root_.ReductionDsl.iterM (fun a => wireEval (reSampC f body) (.cons a ρ)) k (e.eval ρ)),
          v = exactX A (pqEMF w) EC (reSampC f body) (.cons a ρ)} ≤
          (compXPoly qArity (bInv :: envS) body).1.eval M N :=
        nat_sSup_le fun _ ⟨k, _, a, ha, heq⟩ => heq ▸
          (ihb (bInv :: envS) (.cons a ρ) ⟨hIterInv k a ha, hρ⟩ hL.2.2 hok.1.1.1.2).1
      refine ⟨?_, hIterInv n⟩; simp only [reSampC, exactX]
      exact XPoly.add_le hXe (by rw [← XPoly.eval_mulM _ hok.1.2 hok.2 M N]; exact Nat.mul_le_mul hL.1 hSup)
  | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      intro _ _ _ _ hok; simp [compXPoly] at hok

/-! ### 3.1. Renaming & `dispatchKeyIndQ` Transfer for `exactX` -/

private theorem env_lift1 {Γ Δ : List (Ty pqAtomicSig)} {a : Ty pqAtomicSig}
    {ξ : ∀ {u}, Var Γ u → Var Δ u} {ρ : Env Γ} {ρ' : Env Δ}
    (hρ : ∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) (x : a.denote) :
    ∀ {u} (w : Var (a :: Γ) u), (Env.cons x ρ').get (liftRen ξ w) = (Env.cons x ρ).get w
  | _, .zero => rfl
  | _, .succ w => hρ w

private theorem exprExtra_rename {E : ExtCode pqAtomicOps} :
    ∀ {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (e : Expr pqAtomicOps Γ t)
      (ξ : ∀ {u}, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ),
      (∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) →
      exprExtra E (exprRename ξ e) ρ' = exprExtra E e ρ := by
  intro Γ Δ t e; induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _ _ _; rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
      intro ξ ρ ρ' hρ; simp only [exprRename, exprExtra, ih1 ξ ρ ρ' hρ, ih2 ξ ρ ρ' hρ]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih =>
      intro ξ ρ ρ' hρ; simp only [exprRename, exprExtra, ih ξ ρ ρ' hρ]
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
      intro ξ ρ ρ' hρ; simp only [exprRename, exprExtra, ih1 ξ ρ ρ' hρ, ih2 ξ ρ ρ' hρ, ih3 ξ ρ ρ' hρ]
  | op _ a ih =>
      intro ξ ρ ρ' hρ; simp only [exprRename, exprExtra, ih ξ ρ ρ' hρ, exprRename_eval a ξ ρ ρ' hρ]
  | caseOpt e _ _ ihe ihn ihs =>
      intro ξ ρ ρ' hρ
      simp only [exprRename, exprExtra, ihe ξ ρ ρ' hρ, ihn ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => rfl
      | some v => exact congrArg (_ + ·) (ihs _ (.cons v ρ) _ (env_lift1 hρ v))
  | caseSum e _ _ ihe ihl ihr =>
      intro ξ ρ ρ' hρ; simp only [exprRename, exprExtra, ihe ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl a => exact congrArg (_ + ·) (ihl _ (.cons a ρ) _ (env_lift1 hρ a))
      | inr b => exact congrArg (_ + ·) (ihr _ (.cons b ρ) _ (env_lift1 hρ b))
  | letE x _ ihx ihb =>
      intro ξ ρ ρ' hρ
      simp only [exprRename, exprExtra, ihx ξ ρ ρ' hρ, exprRename_eval x ξ ρ ρ' hρ,
        ihb _ (.cons (x.eval ρ) ρ) _ (env_lift1 hρ _)]
  | findB _ l _ ihl ihq | anyB _ l _ ihl ihq | mapB _ l _ ihl ihq =>
      intro ξ ρ ρ' hρ; simp only [exprRename, exprExtra, ihl ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ]
      congr 1; unfold loopX; congr 1
      exact List.map_congr_left fun x _ => ihq _ (.cons x ρ) _ (env_lift1 hρ x)
  | foldrB K l z f ihl ihz ihf =>
      intro ξ ρ ρ' hρ
      simp only [exprRename, exprExtra, ihl ξ ρ ρ' hρ, ihz ξ ρ ρ' hρ,
        exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
      have hBody : ∀ x acc,
          (exprRename (fun {_} => liftRen (liftRen ξ)) f).eval (.cons x (.cons acc ρ')) =
            f.eval (.cons x (.cons acc ρ)) ∧
          exprExtra E (exprRename (fun {_} => liftRen (liftRen ξ)) f) (.cons x (.cons acc ρ')) =
            exprExtra E f (.cons x (.cons acc ρ)) := fun x acc =>
        ⟨exprRename_eval f _ _ _ (env_lift1 (env_lift1 hρ acc) x),
          ihf _ _ _ (env_lift1 (env_lift1 hρ acc) x)⟩
      congr 1; generalize (l.eval ρ).take K = xs
      change foldrX (fun x acc => (exprRename (fun {_} => liftRen (liftRen ξ)) f).eval (.cons x (.cons acc ρ')))
        (fun x acc => exprExtra E (exprRename (fun {_} => liftRen (liftRen ξ)) f) (.cons x (.cons acc ρ'))) xs (z.eval ρ) = _
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          have hfr : xs.foldr (fun x acc => (exprRename (fun {_} => liftRen (liftRen ξ)) f).eval (.cons x (.cons acc ρ')))
              (z.eval ρ) = xs.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ) := by
            clear ih; induction xs with
            | nil => rfl
            | cons y ys ihy => simp only [List.foldr_cons, ihy, (hBody y _).1]
          simp only [foldrX, ih, hfr, (hBody x _).2]

private theorem reSampC_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (cm : Comp pqAtomicOps I Γ t) :
    reSampC f (compRename ξ cm) = compRename ξ (reSampC f cm) := by
  induction cm generalizing Δ <;> first | rfl | simp [reSampC, compRename, *]

private theorem exactX_compRename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {A : AnsPred I} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps I}
    {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (cm : Comp pqAtomicOps I Γ t)
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (ρ : Env Γ) (ρ' : Env Δ)
    (hρ : ∀ {u} (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) :
    exactX A E EC (compRename ξ cm) ρ' = exactX A E EC cm ρ := by
  induction cm generalizing Δ with
  | ret e | sample _ e | query _ e =>
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
  | bind c _ ihc ihk =>
      simp only [compRename, exactX, ihc ξ ρ ρ' hρ, wireEval_rename c ξ ρ ρ' hρ]
      congr 2; ext y
      exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ (ihk _ _ _ (env_lift1 hρ x)).symm⟩,
        fun ⟨x, hx, h⟩ => ⟨x, hx, h ▸ ihk _ _ _ (env_lift1 hρ x)⟩⟩
  | ite b _ _ ihc ihd =>
      simp only [compRename, exactX, exprExtra_rename b ξ ρ ρ' hρ, exprRename_eval b ξ ρ ρ' hρ,
        ihc ξ ρ ρ' hρ, ihd ξ ρ ρ' hρ]
  | caseOpt e _ _ ihn ihs =>
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ, ihn ξ ρ ρ' hρ]
      cases e.eval ρ with
      | none => rfl
      | some v => exact congrArg (_ + ·) (ihs _ _ _ (env_lift1 hρ v))
  | caseSum e _ _ ihl ihr =>
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
      cases e.eval ρ with
      | inl a => exact congrArg (_ + ·) (ihl _ _ _ (env_lift1 hρ a))
      | inr b => exact congrArg (_ + ·) (ihr _ _ _ (env_lift1 hρ b))
  | iter _ e body ihb =>
      simp only [compRename, exactX, exprExtra_rename e ξ ρ ρ' hρ, exprRename_eval e ξ ρ ρ' hρ]
      have hw : (fun a => wireEval (compRename (fun {u} => liftRen ξ) body) (.cons a ρ')) =
          (fun a => wireEval body (.cons a ρ)) :=
        funext fun a => wireEval_rename body _ (.cons a ρ) _ (env_lift1 hρ a)
      congr 3; ext v; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun a => ?_
      rw [hw, ihb _ _ _ (env_lift1 hρ a)]
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
      simp only [compRename, exactX, exprExtra_rename l ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ]
      congr 1; unfold loopX; congr 1; exact List.map_congr_left fun x _ => ihp _ _ _ (env_lift1 hρ x)
  | consumeFirstM _ l _ mk ihp =>
      simp only [compRename, exactX, exprExtra_rename l ξ ρ ρ' hρ, exprRename_eval l ξ ρ ρ' hρ]
      congr 1; unfold loopX; congr 1
      exact List.map_congr_left fun x _ => by
        rw [ihp _ _ _ (env_lift1 hρ x), exprExtra_rename mk _ _ _ (env_lift1 hρ x)]
  | foldM _ l z f ihf =>
      simp only [compRename, exactX, exprExtra_rename l ξ ρ ρ' hρ, exprExtra_rename z ξ ρ ρ' hρ,
        exprRename_eval l ξ ρ ρ' hρ, exprRename_eval z ξ ρ ρ' hρ]
      have hw : (fun x acc => wireEval (compRename (fun {u} => liftRen (liftRen ξ)) f) (.cons x (.cons acc ρ'))) =
          (fun x acc => wireEval f (.cons x (.cons acc ρ))) :=
        funext fun x => funext fun acc =>
          wireEval_rename f _ (.cons x (.cons acc ρ)) _ (env_lift1 (env_lift1 hρ acc) x)
      congr 3; ext v; simp only [Set.mem_ofPred_eq]
      refine exists_congr fun _ => and_congr_right fun _ => exists_congr fun x =>
        and_congr_right fun _ => exists_congr fun acc => ?_
      rw [hw, ihf _ _ _ (env_lift1 (env_lift1 hρ acc) x)]

end XPolyEngine

/-! ## §4. Closed Per-Phase `exactX` Bounds for Both Active Reductions -/

section ClosedExactX

private theorem partnerKeys_valBytesLe {B : ℕ} {pk : partnerKeysT.denote}
    (h : PartnerKeysLenLe B pk) : ValBytesLe B partnerKeysT pk :=
  ⟨h.1, h.2.1, h.2.2.1, by cases hOp : pk.2.2.2.1 with | none => trivial | some x => exact h.2.2.2.1 x hOp,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem drKey_valBytesLe {B : ℕ} {dk : drKeyT.denote} (h : DrKeyLenLe B dk) :
    ValBytesLe B drKeyT dk := ⟨h.1, h.2.1, h.2.2⟩

private theorem sid_valBytesLe {S : Setup} {B : ℕ} (hS : SetupFits32 S) (sid : (sidT S).denote) :
    ValBytesLe B (sidT S) sid := by
  rcases sid with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
  · exact ⟨hS.1, hS.2.2.2.2.1⟩
  · exact ⟨hS.1, hS.2.2.2.2.2⟩
  · exact ⟨hS.1, hS.2.1, hS.2.2.1⟩
  · exact ⟨hS.1, hS.2.1, hS.2.2.2.1⟩

private theorem hndlStateInv_valBytesLe {S : Setup} {b : QueryBudget} {maxChal : ℕ}
    (hS : SetupFits32 S) {st : (hndlStateT S).denote} (h : HndlStateInv S b maxChal 14563 st) :
    ValBytesLe 14563 (hndlStateT S) st :=
  ⟨⟨⟨fun e he => let w := h.prinsWf e he; ⟨trivial, le_trans (le_of_eq w.2.1) (by decide), w.2.2.1, w.2.2.2, trivial⟩,
     fun e he => let w := h.spksWf e he
       ⟨⟨trivial, trivial⟩, ⟨trivial, le_trans (le_of_eq w.2.2.2.1) (by decide), w.2.2.2.2.1, w.2.2.2.2.2.1⟩,
        w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2.1, trivial,
        fun sl hsl => let ws := w.2.2.2.2.2.2.2.2.2 sl hsl; ⟨trivial, ws.2.1, ws.2.2.1, ws.2.2.2⟩⟩,
     fun e he => let w := h.opksWf e he
       ⟨⟨trivial, trivial, trivial⟩, le_trans (le_of_eq w.2.2.2.1) (by decide), w.2.2.2.2.1, w.2.2.2.2.2, trivial⟩,
     h.advWf⟩,
    ⟨fun s hs => let w := h.initWf s hs
       ⟨⟨sid_valBytesLe hS s.1.1, trivial, trivial, trivial, trivial, trivial, trivial⟩,
        partnerKeys_valBytesLe w.1, le_trans (le_of_eq w.2.1) (by decide),
        drKey_valBytesLe w.2.2.1, drKey_valBytesLe w.2.2.2⟩,
     fun r hr => let w := h.respWf r hr
       ⟨⟨sid_valBytesLe hS r.1.1, trivial, trivial, trivial⟩,
        partnerKeys_valBytesLe w.1, drKey_valBytesLe w.2.1, drKey_valBytesLe w.2.2⟩⟩⟩,
   ⟨⟨fun _ _ => ⟨trivial, trivial, trivial⟩, fun _ _ => ⟨trivial, trivial, trivial⟩,
     fun t ht => ⟨trivial, trivial, trivial, le_trans (h.seenWf t ht).2 (by decide)⟩⟩,
    ⟨trivial, trivial, trivial,
     ⟨le_trans h.chalLen.1 (by decide), le_trans h.chalLen.2.1 (by decide), le_trans h.chalLen.2.2 (by decide)⟩,
     ⟨trivial, trivial, trivial, trivial, trivial⟩,
     fun e he => let w := h.prfWf e he
       ⟨⟨trivial, trivial⟩,
        ⟨w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
         by cases hOp : e.2.1.2.2.2 with | none => trivial | some x => exact w.2.2.2.2.2.1 x hOp⟩,
        drKey_valBytesLe w.2.2.2.2.2.2⟩⟩⟩⟩

private theorem exprLoopLe_rename_loc {M : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (e : Expr pqAtomicOps Γ t) :
    exprLoopLe M (exprRename ξ e) ↔ exprLoopLe M e := by
  induction e generalizing Δ <;> simp [exprRename, exprLoopLe, *]

private theorem compLoopLe_rename_loc {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    {M : ℕ} {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (ξ : ∀ {u}, Var Γ u → Var Δ u) (cm : Comp pqAtomicOps I Γ t) :
    compLoopLe M (compRename ξ cm) ↔ compLoopLe M cm := by
  induction cm generalizing Δ <;> simp [compRename, compLoopLe, exprLoopLe_rename_loc, *]

private def chkE (envS : List BShape) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (cap : XPoly) : Bool :=
  let r := exprXPoly envS e; r.2.2 && r.1.leP cap

private def chkC {C : ChallengerOracle} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    (envS : List BShape) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (cap : XPoly) : Bool :=
  let r := compXPoly qArity envS cm; r.2.2 && r.1.leP cap

private theorem exprExtra_of_chkE {w : ℕ} (hw : 64 ≤ w) (M N : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) (envS : List BShape) (ρ : Env Γ) (cap : XPoly)
    (hρ : EnvShapeLe N envS ρ) (hL : exprLoopLe M e) (hChk : chkE envS e cap = true) :
    exprExtra (pqEMF w) e ρ ≤ cap.eval M N := by
  simp only [chkE, Bool.and_eq_true] at hChk
  exact (exprXPoly_sound hw M N e envS ρ hρ hL hChk.1).1.trans (XPoly.eval_le_of_leP hChk.2 M N)

private theorem exactX_of_chkC {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    {f : SampFn (pqAuthChalIface C)} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)} (ctx : QueryXCtx f qArity EC A) (M N : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps (pqAuthChalIface C) Γ t) (envS : List BShape) (ρ : Env Γ)
    (cap : XPoly) (hρ : EnvShapeLe N envS ρ) (hL : compLoopLe M cm)
    (hChk : chkC qArity envS cm cap = true) :
    exactX A (pqEMF w) EC (reSampC f cm) ρ ≤ cap.eval M N := by
  simp only [chkC, Bool.and_eq_true] at hChk
  exact (compXPoly_sound hw qArity ctx M N cm envS ρ hρ hL hChk.1).1.trans (XPoly.eval_le_of_leP hChk.2 M N)

private theorem exactX_letV {C : ChallengerOracle} {w : ℕ} {f : SampFn (pqAuthChalIface C)}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)} {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t)
    (k : Var (t :: Γ) t → Comp pqAtomicOps (pqAuthChalIface C) (t :: Γ) u) (ρ : Env Γ) :
    exactX A (pqEMF w) EC (reSampC f (letV e k)) ρ =
      exprExtra (pqEMF w) e ρ + exactX A (pqEMF w) EC (reSampC f (k .zero)) (.cons (e.eval ρ) ρ) := by
  simp only [letV, reSampC, exactX, wireEval]
  have hImg : ((fun x => exactX A (pqEMF w) EC (reSampC f (k .zero)) (.cons x ρ)) ''
      gsupp (reSampI (pqAuthChalIface C) f) A (pure (e.eval ρ))) =
      {exactX A (pqEMF w) EC (reSampC f (k .zero)) (.cons (e.eval ρ) ρ)} := by
    ext y; exact ⟨fun ⟨_, hx, h⟩ => h ▸ mem_gsupp_pure hx ▸ rfl, fun h => ⟨_, by simp [gsupp], h.symm⟩⟩
  rw [hImg, csSup_singleton]

private theorem exactX_guardOnline_le {C : ChallengerOracle} {w : ℕ} {f : SampFn (pqAuthChalIface C)}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)} (S : Setup) (b : QueryBudget) {qT : Ty pqAtomicSig}
    (body : Var [qT, hndlStateT S, keyIndQT S] qT → Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
      Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)))
    (ρ : Env [qT, hndlStateT S, keyIndQT S]) {B : ℕ}
    (hB : exactX A (pqEMF w) EC (reSampC f (body .zero (.succ .zero))) ρ ≤ B) :
    exactX A (pqEMF w) EC (reSampC f (guardOnline S b body)) ρ ≤ B := by
  simp only [guardOnline, reSampC, exactX, stOnCnt, stCtrs, stCtrl, hv, HExt.wk, rNone, exprExtra,
    Nat.zero_add, Nat.add_zero]
  split_ifs; exact hB; exact Nat.zero_le B

private theorem exactX_ite_branch_le {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    {f : SampFn (pqAuthChalIface C)} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)} (ctx : QueryXCtx f qArity EC A) (M N : ℕ)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cond : Expr pqAtomicOps Γ .bool) (c d : Comp pqAtomicOps (pqAuthChalIface C) Γ t)
    (envPre envThen envElse : List BShape) (ρ : Env Γ) (capPre capThen capElse : XPoly)
    (hPre : EnvShapeLe N envPre ρ) (hThen : cond.eval ρ = true → EnvShapeLe N envThen ρ)
    (hElse : cond.eval ρ = false → EnvShapeLe N envElse ρ) (hL : compLoopLe M (.ite cond c d))
    (hPreChk : chkE envPre cond capPre = true) (hThenChk : chkC qArity envThen c capThen = true)
    (hElseChk : chkC qArity envElse d capElse = true) :
    exactX A (pqEMF w) EC (reSampC f (.ite cond c d)) ρ ≤
      capPre.eval M N + max (capThen.eval M N) (capElse.eval M N) := by
  have hXc := exprExtra_of_chkE hw M N cond envPre ρ capPre hPre hL.1 hPreChk
  simp only [reSampC, exactX]
  cases hc : cond.eval ρ with
  | true =>
      have hXt := exactX_of_chkC hw qArity ctx M N c envThen ρ capThen (hThen hc) hL.2.1 hThenChk
      simp only [↓reduceIte]; exact Nat.add_le_add hXc (hXt.trans (le_max_left _ _))
  | false =>
      have hXe := exactX_of_chkC hw qArity ctx M N d envElse ρ capElse (hElse hc) hL.2.2 hElseChk
      simp only [Bool.false_eq_true, ↓reduceIte]; exact Nat.add_le_add hXc (hXe.trans (le_max_right _ _))

private theorem exactX_reSampC_wkRen1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {A : AnsPred I} {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI I f)}
    {A0 B0 R : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)}
    (cm : Comp pqAtomicOps I (A0 :: Γ) R) (a : A0.denote) (b : B0.denote) (ρ : Env Γ) :
    exactX (I := reSampI I f) A E EC (reSampC f (compRename wkRen1 cm)) (.cons a (.cons b ρ)) =
      exactX (I := reSampI I f) A E EC (reSampC f cm) (.cons a ρ) := by
  rw [reSampC_compRename]
  exact exactX_compRename (I := reSampI I f) (reSampC f cm) wkRen1 (.cons a ρ)
    (.cons a (.cons b ρ)) fun | .zero => rfl | .succ _ => rfl

private abbrev ArmC (C : ChallengerOracle) (S : Setup) (qT R : Ty pqAtomicSig) :=
  Comp pqAtomicOps (pqAuthChalIface C) [qT, hndlStateT S, keyIndQT S] R

private theorem compLoopLe_dispatchKeyIndQ_elim {C : ChallengerOracle} {M : ℕ}
    (S : Setup) {R : Ty pqAtomicSig}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (h : compLoopLe M (dispatchKeyIndQ (I := pqAuthChalIface C) S
        (.var (Γ := [hndlStateT S, keyIndQT S]) (.succ .zero)) (R := R)
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) :
    compLoopLe M a1 ∧ compLoopLe M a2 ∧ compLoopLe M a3 ∧ compLoopLe M a4 ∧
    compLoopLe M a5 ∧ compLoopLe M a6 ∧ compLoopLe M a7 ∧ compLoopLe M a8 ∧
    compLoopLe M a9 ∧ compLoopLe M a10 ∧ compLoopLe M a11 ∧ compLoopLe M a12 ∧
    compLoopLe M a13 ∧ compLoopLe M a14 := by
  simp only [dispatchKeyIndQ, compLoopLe, exprLoopLe, Expr.v0, compLoopLe_rename_loc] at h
  rcases h with ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, _, h7, _, h8, _, h9, _, h10, _, h11, _, h12, _, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩

private theorem dispatchKeyIndQ_exactX {C : ChallengerOracle}
    (f : SampFn (pqAuthChalIface C)) {A : AnsPred (pqAuthChalIface C)}
    {E : ExtCode pqAtomicOps} {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    (S : Setup) {R : Ty pqAtomicSig}
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)
    (st : (hndlStateT S).denote) (q : KeyIndQuery S) :
    let ρ : Env [hndlStateT S, keyIndQT S] := .cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)
    let ex {qT} (a : ArmC C S qT R) (v : qT.denote) :=
      exactX (I := reSampI (pqAuthChalIface C) f) A E EC (reSampC f a) (.cons v ρ)
    exactX (I := reSampI (pqAuthChalIface C) f) A E EC
      (reSampC f (dispatchKeyIndQ (I := pqAuthChalIface C) S (.var (.succ .zero)) (R := R)
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) ρ =
      match q with
      | .initPrin u => ex a1 u | .corruptIK u => ex a2 u
      | .genSPK u j => ex a3 (u, j) | .genOPK u j o => ex a4 (u, j, o)
      | .initiateOPK u i bu => ex a5 (u, i, bundleV bu)
      | .initiateNoOPK u i bu => ex a6 (u, i, bundleV bu)
      | .acceptOPK k j o hdr => ex a7 (k, j, o, hdrV hdr)
      | .acceptNoOPK k j l hdr => ex a8 (k, j, l, hdrV hdr)
      | .testSession sid => ex a9 (sidV sid) | .roQuery sec => ex a10 sec
      | .revealDhSecrets => ex a11 () | .revealSessionKey sid => ex a12 (sidV sid)
      | .registerKey sk => ex a13 sk | .revealSpkSk u j => ex a14 (u, j) := by
  intro ρ ex
  cases q <;> (
    simp only [dispatchKeyIndQ, pqKeyIndCodec, keyIndCodec, keyIndQenc, reSampC, exactX,
      exprExtra, Expr.eval, Expr.v0, Env.get, Sum.elim, Nat.zero_add, ρ, ex]
    try simp only [exactX_reSampC_wkRen1])

/-! ### 4.2. Init & Finish `exactX` Bounds -/

private theorem exactX_init_le {C : ChallengerOracle} {cAr w : ℕ} {inT outT : Ty pqAtomicSig}
    {f : SampFn (pqAuthChalIface C)}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)}
    (hw : 64 ≤ w) (ctx : QueryXCtx f (chalQueryArity C cAr) EC A)
    (cm : Comp pqAtomicOps (pqAuthChalIface C) [inT] outT) (x : inT.denote)
    (hLoop : compLoopLe 0 cm) (hChk : chkC (chalQueryArity C cAr) [.any] cm ⟨1000000000, 0, 0, 0⟩ = true) :
    exactX A (pqEMF w) EC (reSampC f cm) (.cons x .nil) ≤ 1000000000 :=
  (exactX_of_chkC hw _ ctx 0 0 cm [.any] (.cons x .nil) ⟨1000000000, 0, 0, 0⟩
    ⟨trivial, trivial⟩ hLoop hChk).trans (by simp [XPoly.eval])

/-- O(1) `exactX` bound (`≤ 1000000000`) for `hndlKemCcaRunRed.init` on arbitrary wire inputs. -/
theorem exactX_kemCcaInit_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hWin : RAMWordWindow w)
    (x : kemChalInT.denote) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).init)
      (.cons x .nil) ≤ 1000000000 :=
  exactX_init_le hWin.1 (queryXCtx_kemCca hWin) (hndlKemCcaClampedInitC S b) x
    (by simp only [hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex, mkState, ePbLen,
      eEmptyPb, pqOp, hv, compLoopLe, exprLoopLe, and_self])
    (by dsimp only [chkC]; as_aux_lemma => kernel_rfl)

/-- O(1) `exactX` bound (`≤ 1000000000`) for `hndlHkdfPrfRunRed.init`. -/
theorem exactX_hkdfPrfInit_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w : ℕ} (hWin : RAMWordWindow w) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).init)
      (.cons () .nil) ≤ 1000000000 :=
  exactX_init_le hWin.1 (queryXCtx_hkdfPrf hWin) (hndlHkdfPrfInitC S b) ()
    (by simp only [hndlHkdfPrfInitC, bindV, sampBool, sampIndex, mkState, eEmptyPb, pqOp, hv,
      compLoopLe, exprLoopLe, and_self])
    (by dsimp only [chkC]; as_aux_lemma => kernel_rfl)

private theorem exactX_finishQuad_le {C : ChallengerOracle} {cAr : ℕ}
    (S : Setup) (b : QueryBudget) (hybridCheck : Bool) {w maxChal : ℕ}
    {f : SampFn (pqAuthChalIface C)}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)}
    (hw : 64 ≤ w) (ctx : QueryXCtx f (chalQueryArity C cAr) EC A) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (bOut : Bool) :
    exactX A (pqEMF w) EC (reSampC f (hndlFinishQuadC (C := C) S b hybridCheck))
      (.cons st (.cons (t := .bool) bOut .nil)) ≤ hndlXFin S b := by
  have hChk : chkC (chalQueryArity C cAr) [.flat 14563, .flat 0]
      (hndlFinishQuadC (C := C) S b hybridCheck) ⟨1000000000, 500000000, 500000000, 0⟩ = true := by
    cases hybridCheck <;> (dsimp only [chkC]; as_aux_lemma => kernel_rfl)
  have h := exactX_of_chkC hw (chalQueryArity C cAr) ctx (activeMOn S b) 0
    (hndlFinishQuadC (C := C) S b hybridCheck) [.flat 14563, .flat 0]
    (.cons st (.cons (t := .bool) bOut .nil)) ⟨1000000000, 500000000, 500000000, 0⟩
    ⟨hndlStateInv_valBytesLe hS hSt, trivial, trivial⟩ (hndlFinishQuadC_loopLe S b hybridCheck) hChk
  exact h.trans (le_of_eq (by simp only [XPoly.eval, hndlXFin]; ring))

/-- Quadratic `exactX` bound (`≤ hndlXFin S b`) for `hndlKemCcaRunRed.finish`. -/
theorem exactX_finishQuad_kemCca_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (bOut : Bool) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).finish)
      (.cons st (.cons (t := .bool) bOut .nil)) ≤ hndlXFin S b :=
  exactX_finishQuad_le S b hybridCheck hWin.1 (queryXCtx_kemCca hWin) hS hSt bOut

/-- Quadratic `exactX` bound (`≤ hndlXFin S b`) for `hndlHkdfPrfRunRed.finish`. -/
theorem exactX_finishQuad_hkdfPrf_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (bOut : Bool) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).finish)
      (.cons st (.cons (t := .bool) bOut .nil)) ≤ hndlXFin S b :=
  exactX_finishQuad_le S b hybridCheck hWin.1 (queryXCtx_hkdfPrf hWin) hS hSt bOut

/-! ### 4.3. Handle Phase Per-Arm `exactX` Certificates & Unified Polymorphic Dispatch -/

private def kind0Cap : XPoly := ⟨3999000000, 3999000000, 0, 150⟩
private def kind1Cap : XPoly := ⟨9100000, 0, 0, 49⟩
private def buShapeLenOk : BShape :=
  .pair (.flat 32) (.pair (.flat 0) (.pair (.flat 32) (.pair .sig
    (.pair (.flat 32) (.pair (.flat 0) (.pair (.flat 1568) .sig))))))
private def qShapeInit : BShape := .pair (.flat 0) (.pair (.flat 0) .any)
private def qShapeAccept : BShape := .pair (.flat 0) (.pair (.flat 0) (.pair (.flat 0) .any))

private abbrev InitPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : List (Ty pqAtomicSig)},
    Var Δ (hndlStateT S) → Var Δ bundleT → Var Δ (PB 32) → Var Δ (PB 32) →
    Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ
      (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))

private abbrev DecPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : List (Ty pqAtomicSig)},
    Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT → Var Δ (PB 32) →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    Comp pqAtomicOps (pqAuthChalIface C) Δ
      (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))

private def envZ (k : ℕ) (s : BShape) : List BShape :=
  List.replicate k (.flat 0) ++ [s, .flat 14563, .any]

private abbrev actInitOpk {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : InitPlugT C S) :=
  initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
    (fun q => .fst q) (fun q => .snd (.snd q)) p

private abbrev actInitNoOpk {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : InitPlugT C S) :=
  initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
    (fun q => .fst q) (fun q => .snd (.snd q)) p

private abbrev actAcceptOpk {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : DecPlugT C S) :=
  acceptCoreC S b true
    (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
    (fun q => .snd (.snd (.snd q))) p

private abbrev actAcceptNoOpk {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (p : DecPlugT C S) :=
  acceptCoreC S b false
    (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
    (fun q => .snd (.snd (.snd q))) p

private def genericHandleC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh isChalGen : Bool) (initPlug : InitPlugT C S) (decPlug : DecPlugT C S) :
    Comp pqAtomicOps (pqAuthChalIface C) [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)) :=
  dispatchKeyIndQ S (.var (.succ .zero))
    (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b isChalGen) (genOPKArm S b)
    (actInitOpk S b initPlug) (actInitNoOpk S b initPlug)
    (actAcceptOpk S b decPlug) (actAcceptNoOpk S b decPlug)
    (testSessionArm S b) (roQueryArm S roMode) (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b) (registerKeyArm S b) (revealSpkSkArm S b)

private theorem exactX_registerKeyArm_le {C : ChallengerOracle} {cAr w : ℕ} (hw : 64 ≤ w)
    {f : SampFn (pqAuthChalIface C)}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)}
    (ctx : QueryXCtx f (chalQueryArity C cAr) EC A) (S : Setup) (b : QueryBudget)
    {maxChal n : ℕ} (hS : SetupFits32 S) {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b maxChal 14563 st) (sk : Bytes) (rawQ : (keyIndQT S).denote)
    (hL : compLoopLe (activeMOn S b) (registerKeyArm (C := C) S b)) :
    exactX A (pqEMF w) EC (reSampC f (registerKeyArm (C := C) S b))
      (.cons (t := PB 32) sk (.cons st (.cons rawQ .nil))) ≤ kind0Cap.eval (activeMOn S b) n := by
  have hStV := hndlStateInv_valBytesLe hS hSt
  have hThenChk : ∀ {c : ArmC C S (PB 32) (.prod keyIndRT (hndlStateT S))},
      registerKeyArm (C := C) S b = guardOnline S b (fun sk st =>
        .ite (.eqN (ePbLen 32 (hv sk)) (.nat 32)) c (.ret (.pair rNone (incOnState (hv st))))) →
      chkC (chalQueryArity C cAr) [.flat 32, .flat 14563, .any] c ⟨3998000000, 3999000000, 0, 0⟩ = true := by
    intro _ h; cases h; dsimp only [chkC]; as_aux_lemma => kernel_rfl
  refine exactX_guardOnline_le S b _ _ ?_
  have hIte := exactX_ite_branch_le hw (chalQueryArity C cAr) ctx (activeMOn S b) n _ _ _
    [.any, .flat 14563, .any] [.flat 32, .flat 14563, .any] [.any, .flat 14563, .any]
    (.cons (t := PB 32) sk (.cons st (.cons rawQ .nil)))
    ⟨1000, 0, 0, 0⟩ ⟨3998000000, 3999000000, 0, 0⟩ ⟨1000, 0, 0, 0⟩
    ⟨trivial, hStV, trivial, trivial⟩
    (fun hc => by
      simp only [Expr.eval, ePbLen, pqOp, hv, HExt.wk, Env.get, pqAtomicOps,
        AtomicPureOp.eval, decide_eq_true_eq] at hc
      exact ⟨le_of_eq hc, hStV, trivial, trivial⟩)
    (fun _ => ⟨trivial, hStV, trivial, trivial⟩) hL.2.1
    (by dsimp only [chkE]; as_aux_lemma => kernel_rfl) (hThenChk rfl)
    (by dsimp only [chkC]; as_aux_lemma => kernel_rfl)
  exact hIte.trans (by simp only [XPoly.eval, kind0Cap]; omega)

private abbrev AcceptCoreOk {C : ChallengerOracle} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getK : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getJ : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv))
    (getOL : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
    (getHdr : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT)
    (decKdfPlug : DecPlugT C S) (qShape : BShape) : Prop :=
  ∀ {cond c d},
    acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug =
      guardOnline S b (fun q _ =>
        letV (mkSid (hv q)) fun _ => letV (eFinVal (getK (hv q))) fun _ =>
        letV (eFinVal (getJ (hv q))) fun _ => letV (getOL (hv q)) fun _ =>
        letV (getHdr (hv q)) fun _ => .ite cond c d) →
    (chkE (envZ 0 qShape) (mkSid (Δ := [qT, hndlStateT S, keyIndQT S]) (.var .zero)) ⟨100000, 0, 0, 0⟩ &&
     chkE (envZ 1 qShape) (eFinVal (getK (Δ := [sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero)))) ⟨100000, 0, 0, 0⟩ &&
     chkE (envZ 2 qShape) (eFinVal (getJ (Δ := [.nat, sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ .zero))))) ⟨100000, 0, 0, 0⟩ &&
     chkE (envZ 3 qShape) (getOL (Δ := [.nat, .nat, sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ (.succ .zero))))) ⟨100000, 0, 0, 0⟩ &&
     chkE (envZ 4 qShape) (getHdr (Δ := [.nat, .nat, .nat, sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ (.succ (.succ (.succ .zero)))))) ⟨100000, 0, 0, 0⟩ &&
     chkE (.any :: envZ 4 qShape) cond ⟨1000000, 1000000, 0, 0⟩ &&
     chkC qArity (.flat 1568 :: envZ 4 qShape) c ⟨3997000000, 3998000000, 0, 0⟩ &&
     chkC qArity (.any :: envZ 4 qShape) d ⟨1000, 0, 0, 0⟩) = true

private abbrev InitCoreOk {C : ChallengerOracle} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getU : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getBu : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT)
    (kdfPlug : InitPlugT C S) (qShape : BShape) : Prop :=
  ∀ {cond c d},
    initiateCoreC S b isOpk mkSid getU getBu kdfPlug =
      guardOnline S b (fun q _ => letV (mkSid (hv q)) fun _ => letV (getBu (hv q)) fun _ => .ite cond c d) →
    (chkE (envZ 0 qShape) (mkSid (Δ := [qT, hndlStateT S, keyIndQT S]) (.var .zero)) ⟨100000, 0, 0, 0⟩ &&
     chkE (envZ 1 qShape) (getBu (Δ := [sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero))) ⟨100000, 0, 0, 0⟩ &&
     chkE (.any :: envZ 1 qShape) cond ⟨1000000, 1000000, 0, 0⟩ &&
     chkC qArity (buShapeLenOk :: envZ 1 qShape) c ⟨3997000000, 3998000000, 0, 150⟩ &&
     chkC qArity (.any :: envZ 1 qShape) d ⟨1000, 0, 0, 0⟩) = true

private theorem exactX_acceptCore_le {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    {f : SampFn (pqAuthChalIface C)} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)} (ctx : QueryXCtx f qArity EC A)
    (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getK : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getJ : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_recv))
    (getOL : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ .nat)
    (getHdr : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ hdrT)
    (decKdfPlug : DecPlugT C S) {maxChal n : ℕ} (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (qShape : BShape) (q : qT.denote) (hqS : qShape.val n qT q) (rawQ : (keyIndQT S).denote)
    (hL : compLoopLe (activeMOn S b) (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug))
    (hAllOk : AcceptCoreOk qArity S b isOpk mkSid getK getJ getOL getHdr decKdfPlug qShape) :
    exactX A (pqEMF w) EC (reSampC f (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decKdfPlug))
      (.cons q (.cons st (.cons rawQ .nil))) ≤ kind0Cap.eval (activeMOn S b) n := by
  have hChk := hAllOk rfl; simp only [Bool.and_eq_true] at hChk
  obtain ⟨⟨⟨⟨⟨⟨⟨hC1, hC2⟩, hC3⟩, hC4⟩, hC5⟩, hCc⟩, hCt⟩, hCd⟩ := hChk
  unfold acceptCoreC at hL ⊢; refine exactX_guardOnline_le S b _ _ ?_
  rw [exactX_letV, exactX_letV, exactX_letV, exactX_letV, exactX_letV]
  set ρ0 : Env [qT, hndlStateT S, keyIndQT S] := .cons q (.cons st (.cons rawQ .nil))
  have hρ0 : EnvShapeLe n (envZ 0 qShape) ρ0 := ⟨hqS, hndlStateInv_valBytesLe hS hSt, trivial, trivial⟩
  have hX1 := exprExtra_of_chkE hw (activeMOn S b) n _ _ ρ0 _ hρ0 hL.2.1.1 hC1
  set ρ1 := Env.cons ((mkSid (.var .zero)).eval ρ0) ρ0
  have hρ1 : EnvShapeLe n (envZ 1 qShape) ρ1 := ⟨sid_valBytesLe hS _, hρ0⟩
  have hX2 := exprExtra_of_chkE hw (activeMOn S b) n _ _ ρ1 _ hρ1 hL.2.1.2.1 hC2
  set ρ2 := Env.cons ((eFinVal (getK (.var (.succ .zero)))).eval ρ1) ρ1
  have hρ2 : EnvShapeLe n (envZ 2 qShape) ρ2 := ⟨trivial, hρ1⟩
  have hX3 := exprExtra_of_chkE hw (activeMOn S b) n _ _ ρ2 _ hρ2 hL.2.1.2.2.1 hC3
  set ρ3 := Env.cons ((eFinVal (getJ (.var (.succ (.succ .zero))))).eval ρ2) ρ2
  have hρ3 : EnvShapeLe n (envZ 3 qShape) ρ3 := ⟨trivial, hρ2⟩
  have hX4 := exprExtra_of_chkE hw (activeMOn S b) n _ _ ρ3 _ hρ3 hL.2.1.2.2.2.1 hC4
  set ρ4 := Env.cons ((getOL (.var (.succ (.succ (.succ .zero))))).eval ρ3) ρ3
  have hρ4 : EnvShapeLe n (envZ 4 qShape) ρ4 := ⟨trivial, hρ3⟩
  have hX5 := exprExtra_of_chkE hw (activeMOn S b) n _ _ ρ4 _ hρ4 hL.2.1.2.2.2.2.1 hC5
  set hdrV := (getHdr (.var (.succ (.succ (.succ (.succ .zero)))))).eval ρ4
  have hIte := exactX_ite_branch_le hw qArity ctx (activeMOn S b) n _ _ _
    (.any :: envZ 4 qShape) (.flat 1568 :: envZ 4 qShape) (.any :: envZ 4 qShape)
    (.cons hdrV ρ4) ⟨1000000, 1000000, 0, 0⟩ ⟨3997000000, 3998000000, 0, 0⟩ ⟨1000, 0, 0, 0⟩
    ⟨trivial, hρ4⟩
    (fun hc => by
      simp only [Expr.eval, Bool.and_eq_true, decide_eq_true_eq, ePbLen, pqOp, hv, HExt.wk,
        pqAtomicOps, AtomicPureOp.eval, hdIkAPk, hdEkAPk, hdKemCt, Env.get] at hc
      have h3 : hdrV.2.2.2.2.2.length = kyberCtLen := hc.1.2.2.2.2.2.1
      refine ⟨⟨le_trans (le_of_eq hc.1.2.2.2.1) (by decide), le_trans (le_of_eq hc.1.2.2.2.2.1) (by decide),
        trivial, by cases hdrV.2.2.2.1 <;> trivial, trivial, ?_⟩, hρ4⟩
      change hdrV.2.2.2.2.2.length ≤ 1568; unfold kyberCtLen at h3; omega)
    (fun _ => ⟨trivial, hρ4⟩) hL.2.1.2.2.2.2.2 hCc hCt hCd
  refine (Nat.add_le_add hX1 (Nat.add_le_add hX2 (Nat.add_le_add hX3
    (Nat.add_le_add hX4 (Nat.add_le_add hX5 hIte))))).trans ?_
  simp only [XPoly.eval, kind0Cap]; omega

private theorem exactX_initiateCore_le {C : ChallengerOracle} {w : ℕ} (hw : 64 ≤ w)
    {f : SampFn (pqAuthChalIface C)} (qArity : (pqAuthChalIface C).Tag → ℕ × Bool)
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)} (ctx : QueryXCtx f qArity EC A)
    (S : Setup) (b : QueryBudget) (isOpk : Bool) {qT : Ty pqAtomicSig}
    (mkSid : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (sidT S))
    (getU : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ (FinT S.N_id))
    (getBu : ∀ {Δ}, Expr pqAtomicOps Δ qT → Expr pqAtomicOps Δ bundleT)
    (kdfPlug : InitPlugT C S) {maxChal n : ℕ} (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (qShape : BShape) (q : qT.denote) (hqS : qShape.val n qT q) (rawQ : (keyIndQT S).denote)
    (hSigLe : ∀ sidV : (sidT S).denote,
      (BitCodec.encode ((getBu (Δ := [sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero))).eval
        (.cons sidV (.cons q (.cons st (.cons rawQ .nil))))).2.2.2.1).length ≤ n ∧
      (BitCodec.encode ((getBu (Δ := [sidT S, qT, hndlStateT S, keyIndQT S]) (.var (.succ .zero))).eval
        (.cons sidV (.cons q (.cons st (.cons rawQ .nil))))).2.2.2.2.2.2.2).length ≤ n)
    (hL : compLoopLe (activeMOn S b) (initiateCoreC S b isOpk mkSid getU getBu kdfPlug))
    (hAllOk : InitCoreOk qArity S b isOpk mkSid getU getBu kdfPlug qShape) :
    exactX A (pqEMF w) EC (reSampC f (initiateCoreC S b isOpk mkSid getU getBu kdfPlug))
      (.cons q (.cons st (.cons rawQ .nil))) ≤ kind0Cap.eval (activeMOn S b) n := by
  have hChk := hAllOk rfl; simp only [Bool.and_eq_true] at hChk
  obtain ⟨⟨⟨⟨hC1, hC2⟩, hCc⟩, hCt⟩, hCd⟩ := hChk
  unfold initiateCoreC at hL ⊢; refine exactX_guardOnline_le S b _ _ ?_
  rw [exactX_letV, exactX_letV]
  set ρ0 : Env [qT, hndlStateT S, keyIndQT S] := .cons q (.cons st (.cons rawQ .nil))
  have hρ0 : EnvShapeLe n (envZ 0 qShape) ρ0 := ⟨hqS, hndlStateInv_valBytesLe hS hSt, trivial, trivial⟩
  have hX1 := exprExtra_of_chkE hw (activeMOn S b) n _ _ ρ0 _ hρ0 hL.2.1.1 hC1
  set sidV := (mkSid (.var .zero)).eval ρ0
  have hρ1 : EnvShapeLe n (envZ 1 qShape) (.cons sidV ρ0) := ⟨sid_valBytesLe hS sidV, hρ0⟩
  have hX2 := exprExtra_of_chkE hw (activeMOn S b) n _ _ (.cons sidV ρ0) _ hρ1 hL.2.1.2.1 hC2
  set buV := (getBu (.var (.succ .zero))).eval (.cons sidV ρ0)
  have hSig := hSigLe sidV
  have hIte := exactX_ite_branch_le hw qArity ctx (activeMOn S b) n _ _ _
    (.any :: envZ 1 qShape) (buShapeLenOk :: envZ 1 qShape) (.any :: envZ 1 qShape)
    (.cons buV (.cons sidV ρ0))
    ⟨1000000, 1000000, 0, 0⟩ ⟨3997000000, 3998000000, 0, 150⟩ ⟨1000, 0, 0, 0⟩
    ⟨trivial, hρ1⟩
    (fun hc => by
      simp only [Expr.eval, Bool.and_eq_true, decide_eq_true_eq, ePbLen, pqOp, hv, HExt.wk,
        pqAtomicOps, AtomicPureOp.eval, buIkB, buSpkB, buPqspkB, buOpkB?, Env.get] at hc
      have h3 : buV.2.2.2.2.2.2.1.length = kyberPkLen := hc.2.1.2.2.1
      have h4 := hc.2.1.2.2.2
      have hOpk : ValBytesLe 32 (.opt (.prod PU32 (PB 32))) buV.2.2.2.2.1 := by
        cases hOp : buV.2.2.2.2.1 with
        | none => trivial
        | some p => rw [hOp] at h4; simp only [decide_eq_true_eq] at h4; exact ⟨trivial, le_of_eq h4⟩
      refine ⟨⟨le_of_eq hc.2.1.1, trivial, le_of_eq hc.2.1.2.1, hSig.1, hOpk, trivial, ?_, hSig.2⟩, hρ1⟩
      change buV.2.2.2.2.2.2.1.length ≤ 1568; unfold kyberPkLen at h3; omega)
    (fun _ => ⟨trivial, hρ1⟩) hL.2.1.2.2 hCc hCt hCd
  exact (Nat.add_le_add hX1 (Nat.add_le_add hX2 hIte)).trans (by simp only [XPoly.eval, kind0Cap]; omega)

private structure PlugXChecks {C : ChallengerOracle} (cAr : ℕ) (S : Setup) (b : QueryBudget)
    (initPlug : InitPlugT C S) (decPlug : DecPlugT C S) : Prop where
  initOpk : InitCoreOk (chalQueryArity C cAr) S b true
    (fun q => .inl (.pair (.fst q) (.fst (.snd q)))) (fun q => .fst q) (fun q => .snd (.snd q)) initPlug qShapeInit
  initNoOpk : InitCoreOk (chalQueryArity C cAr) S b false
    (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q))))) (fun q => .fst q) (fun q => .snd (.snd q)) initPlug qShapeInit
  acceptOpk : AcceptCoreOk (chalQueryArity C cAr) S b true
    (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
    (fun q => .snd (.snd (.snd q))) decPlug qShapeAccept
  acceptNoOpk : AcceptCoreOk (chalQueryArity C cAr) S b false
    (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
    (fun q => .snd (.snd (.snd q))) decPlug qShapeAccept

private theorem kem_plugXChecks (S : Setup) (b : QueryBudget) :
    PlugXChecks (C := kemCcaOracle) 1 S b (kemCcaInitPlug S b) (kemCcaDecPlug S b) where
  initOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl
  initNoOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl
  acceptOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl
  acceptNoOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl

private theorem hkdf_plugXChecks (S : Setup) (b : QueryBudget) :
    PlugXChecks (C := hkdfPrfOracle) 0 S b (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b) where
  initOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl
  initNoOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl
  acceptOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl
  acceptNoOpk := by intro _ _ _ h; cases h; dsimp only [chkE, chkC]; as_aux_lemma => kernel_rfl

private theorem sharedArms_xCheck {C : ChallengerOracle} {cAr : ℕ} (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh isChalGen : Bool) :
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (initPrinArm (C := C) S b) kind0Cap = true ∧
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (corruptIKArm (C := C) S b) kind0Cap = true ∧
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (genSpkArm (C := C) S b isChalGen) kind0Cap = true ∧
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (genOPKArm (C := C) S b) kind0Cap = true ∧
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (testSessionArm (C := C) S b) kind0Cap = true ∧
    chkC (chalQueryArity C cAr) [.sig, .flat 14563, .any] (roQueryArm (C := C) S roMode) kind1Cap = true ∧
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (revealDhSecretsArm (C := C) S b allowRevealDh) kind0Cap = true ∧
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (revealSessionKeyArm (C := C) S b) kind0Cap = true ∧
    chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] (revealSpkSkArm (C := C) S b) kind0Cap = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [chkC]; as_aux_lemma => kernel_rfl
  · dsimp only [chkC]; as_aux_lemma => kernel_rfl
  · cases isChalGen <;> (dsimp only [chkC]; as_aux_lemma => kernel_rfl)
  · dsimp only [chkC]; as_aux_lemma => kernel_rfl
  · dsimp only [chkC]; as_aux_lemma => kernel_rfl
  · cases roMode <;> (dsimp only [chkC]; as_aux_lemma => kernel_rfl)
  · cases allowRevealDh <;> (dsimp only [chkC]; as_aux_lemma => kernel_rfl)
  · dsimp only [chkC]; as_aux_lemma => kernel_rfl
  · dsimp only [chkC]; as_aux_lemma => kernel_rfl

private theorem bu_sigs_le_of_encQ {n : ℕ} {bu : PreKeyBundleInput} {p : List Bool}
    (hq : (p ++ BitCodec.encode bu).length ≤ n) :
    (BitCodec.encode bu.spkSig).length ≤ n ∧ (BitCodec.encode bu.pqspkSig).length ≤ n := by
  have := preKeyBundle_bytes_encode_len_ge bu
  have := bytes_encode_length bu.spkSig; have := bytes_encode_length bu.pqspkSig
  rw [List.length_append] at hq; exact ⟨by omega, by omega⟩

private theorem exactX_handle_step {C : ChallengerOracle} {cAr : ℕ}
    {S : Setup} {b : QueryBudget} (roMode allowRevealDh isChalGen : Bool)
    (initPlug : InitPlugT C S) (decPlug : DecPlugT C S)
    {w maxChal n : ℕ} {f : SampFn (pqAuthChalIface C)}
    {EC : ExtCodeC pqAtomicOps (reSampI (pqAuthChalIface C) f)}
    {A : AnsPred (reSampI (pqAuthChalIface C) f)}
    (hw : 64 ≤ w) (hCtx : QueryXCtx f (chalQueryArity C cAr) EC A)
    (hS : SetupFits32 S) {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n)
    (hLoop : compLoopLe (activeMOn S b) (genericHandleC S b roMode allowRevealDh isChalGen initPlug decPlug))
    (hPlug : PlugXChecks cAr S b initPlug decPlug) :
    exactX A (pqEMF w) EC
      (reSampC f (genericHandleC S b roMode allowRevealDh isChalGen initPlug decPlug))
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      if keyIndQueryKind q = 0 then kind0Cap.eval (activeMOn S b) n
      else kind1Cap.eval (activeMOn S b) n := by
  obtain ⟨hL0, hL1, hL2, hL3, hL4, hL5, hL6, hL7, hL8, hL9, hL10, hL11, hL12, hL13⟩ :=
    compLoopLe_dispatchKeyIndQ_elim S hLoop
  obtain ⟨hC0, hC1, hC2, hC3, hC8, hC9, hC10, hC11, hC13⟩ :=
    sharedArms_xCheck (C := C) (cAr := cAr) S b roMode allowRevealDh isChalGen
  have hStV := hndlStateInv_valBytesLe hS hSt
  have k0 := fun {qT} (cm : ArmC C S qT (.prod keyIndRT (hndlStateT S))) (v : qT.denote)
      (hv : ValBytesLe 0 qT v) (hl : compLoopLe (activeMOn S b) cm)
      (hc : chkC (chalQueryArity C cAr) [.flat 0, .flat 14563, .any] cm kind0Cap = true) =>
    exactX_of_chkC hw _ hCtx (activeMOn S b) n cm [.flat 0, .flat 14563, .any]
      (.cons v (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil))) kind0Cap
      ⟨hv, hStV, trivial, trivial⟩ hl hc
  unfold genericHandleC
  refine (le_of_eq (dispatchKeyIndQ_exactX f (A := A) S _ _ _ _ _ _ _ _ _ _ _ _ _ _ st q)).trans ?_
  cases q with
  | initPrin _ => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ hS.1 hL0 hC0
  | corruptIK _ => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ hS.1 hL1 hC1
  | genSPK _ _ => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ ⟨hS.1, hS.2.1⟩ hL2 hC2
  | genOPK _ _ _ => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ ⟨hS.1, hS.2.1, hS.2.2.1⟩ hL3 hC3
  | initiateOPK _ _ _ =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_initiateCore_le hw _ hCtx S b true _ _ _ initPlug hS hSt
        qShapeInit _ (by exact ⟨hS.1, hS.2.2.2.2.1, trivial⟩) _
        (fun _ => bu_sigs_le_of_encQ hq) hL4 hPlug.initOpk
  | initiateNoOPK _ _ _ =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_initiateCore_le hw _ hCtx S b false _ _ _ initPlug hS hSt
        qShapeInit _ (by exact ⟨hS.1, hS.2.2.2.2.2, trivial⟩) _
        (fun _ => bu_sigs_le_of_encQ hq) hL5 hPlug.initNoOpk
  | acceptOPK _ _ _ _ =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_acceptCore_le hw _ hCtx S b true _ _ _ _ _ decPlug hS hSt
        qShapeAccept _ (by exact ⟨hS.1, hS.2.1, hS.2.2.1, trivial⟩) _ hL6 hPlug.acceptOpk
  | acceptNoOPK _ _ _ _ =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_acceptCore_le hw _ hCtx S b false _ _ _ _ _ decPlug hS hSt
        qShapeAccept _ (by exact ⟨hS.1, hS.2.1, hS.2.2.2.1, trivial⟩) _ hL7 hPlug.acceptNoOpk
  | testSession _ => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ (sid_valBytesLe hS _) hL8 hC8
  | roQuery sec =>
      have hk1 : keyIndQueryKind (S := S) (.roQuery sec) ≠ 0 := by simp [keyIndQueryKind]
      simp only [hk1, ↓reduceIte]
      have hSecLe : (BitCodec.encode sec).length ≤ n := by
        have := keyIndGame_encQ_roQuery_len_ge S sec; have := bytes_encode_length sec; omega
      exact exactX_of_chkC hw _ hCtx (activeMOn S b) n _ [.sig, .flat 14563, .any] _ kind1Cap
        ⟨hSecLe, hStV, trivial, trivial⟩ hL9 hC9
  | revealDhSecrets => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ trivial hL10 hC10
  | revealSessionKey _ => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ (sid_valBytesLe hS _) hL11 hC11
  | registerKey sk =>
      simp only [keyIndQueryKind, ↓reduceIte]
      exact exactX_registerKeyArm_le hw hCtx S b hS hSt sk _ hL12
  | revealSpkSk _ _ => simp only [keyIndQueryKind, ↓reduceIte]; exact k0 _ _ ⟨hS.1, hS.2.1⟩ hL13 hC13

/-- Kind-0 (online) `exactX` bound (`≤ 3999000000 * (activeMOn S b + 1) + 150 * (n + 1)`) for
`hndlKemCcaRunRed.handle`. -/
theorem exactX_kemCcaHandle_kind0_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) (hk : keyIndQueryKind q = 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      3999000000 * (activeMOn S b + 1) + 150 * (n + 1) := by
  intro hw0
  have h := exactX_handle_step roMode allowRevealDh true (kemCcaInitPlug S b) (kemCcaDecPlug S b)
    hWin.1 (queryXCtx_kemCca hWin) hS hSt q hq
    (hndlKemCcaHandleC_loopLe S b roMode allowRevealDh) (kem_plugXChecks S b)
  simp only [hk, ↓reduceIte] at h; exact h.trans (by simp only [XPoly.eval, kind0Cap]; omega)

/-- Kind-1 (`.roQuery`) `exactX` bound (`≤ 49 * (n + 1) + 9100000`) for
`hndlKemCcaRunRed.handle`. -/
theorem exactX_kemCcaHandle_kind1_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) (hk : keyIndQueryKind q ≠ 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqKemCcaIface (pqBaseSampFn w hw0))
      (hndlKemCcaNativeAns keyIndAnsCap) (pqEMF w) (pqECNatKemCca w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlKemCcaRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤ 49 * (n + 1) + 9100000 := by
  intro hw0
  have h := exactX_handle_step roMode allowRevealDh true (kemCcaInitPlug S b) (kemCcaDecPlug S b)
    hWin.1 (queryXCtx_kemCca hWin) hS hSt q hq
    (hndlKemCcaHandleC_loopLe S b roMode allowRevealDh) (kem_plugXChecks S b)
  simp only [hk, ↓reduceIte] at h; exact h.trans (by simp only [XPoly.eval, kind1Cap]; omega)

/-- Kind-0 (online) `exactX` bound (`≤ 3999000000 * (activeMOn S b + 1) + 150 * (n + 1)`) for
`hndlHkdfPrfRunRed.handle`. -/
theorem exactX_hkdfPrfHandle_kind0_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) (hk : keyIndQueryKind q = 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤
      3999000000 * (activeMOn S b + 1) + 150 * (n + 1) := by
  intro hw0
  have h := exactX_handle_step roMode allowRevealDh false (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b)
    hWin.1 (queryXCtx_hkdfPrf hWin) hS hSt q hq
    (hndlHkdfPrfHandleC_loopLe S b roMode allowRevealDh) (hkdf_plugXChecks S b)
  simp only [hk, ↓reduceIte] at h; exact h.trans (by simp only [XPoly.eval, kind0Cap]; omega)

/-- Kind-1 (`.roQuery`) `exactX` bound (`≤ 49 * (n + 1) + 9100000`) for
`hndlHkdfPrfRunRed.handle`. -/
theorem exactX_hkdfPrfHandle_kind1_le (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool) {w maxChal n : ℕ}
    (hWin : RAMWordWindow w) (hS : SetupFits32 S)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) (hk : keyIndQueryKind q ≠ 0) :
    let hw0 : 0 < w := by have := hWin.1; omega
    exactX (I := reSampI pqHkdfPrfIface (pqBaseSampFn w hw0))
      (hndlHkdfPrfNativeAns keyIndAnsCap) (pqEMF w) (pqECNatHkdfPrf w hw0 keyIndAnsCap)
      (reSampC (pqBaseSampFn w hw0) (hndlHkdfPrfRunRed S b roMode allowRevealDh hybridCheck).handle)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) ≤ 49 * (n + 1) + 9100000 := by
  intro hw0
  have h := exactX_handle_step roMode allowRevealDh false (hkdfPrfInitPlug S b) (hkdfPrfDecPlug S b)
    hWin.1 (queryXCtx_hkdfPrf hWin) hS hSt q hq
    (hndlHkdfPrfHandleC_loopLe S b roMode allowRevealDh) (hkdf_plugXChecks S b)
  simp only [hk, ↓reduceIte] at h; exact h.trans (by simp only [XPoly.eval, kind1Cap]; omega)

end ClosedExactX

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveExactX
