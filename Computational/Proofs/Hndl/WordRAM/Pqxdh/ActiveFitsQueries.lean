/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveHandleInv  -- proof-setup: allow-public-import
import Computational.Proofs.MainSecurity.BitCodecProofs
import Computational.Proofs.ReductionDsl.Soundness
import Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.CompileSim
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRangeCut
import Computational.Proofs.WordRAM.Form1.ByteRange
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt
import Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight

/-!
# Word-Size Fits (`compFitsW`), Guarded Query Caps, & Exact `IsQueryBoundP` Bounds (`ActiveFitsQueries`)

Untrusted, proof-side only (`std3` axioms only). Establishes the three remaining dynamic safety
obligations for `hndlKemCcaClampedRed` and `hndlHkdfPrfActiveRed`:

1. **`compFitsW` across `init`, `handle`, `finish` & `reSampC` transfer (§1):**
   - Uniform `ValB M_nat M_len M_b` value bound and syntactic `exprSafeB` / `compSafeB`
     deciders (certified once per arm via `kernel_rfl`, independent of symbolic `S, b`), proving
     `compFitsW w sEnc` for every phase of both reductions under `SetupFits32 S`, `RAMWordWindow w`,
     `RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO`, `HndlStateInv`, and wire-bounded
     inputs `|encode q| ≤ n ≤ nIO`.
2. **Per-phase & per-kind `GuardedQueriesWithin` (§2):**
   - `init` (`0`), `finish` (`0`), `handle` kind 0 (`activeMSend S b + 12 ≤ pqCanonQKind 0`),
     and `handle` kind 1 (`1 ≤ pqCanonQKind 1` via `dispatchKeyIndQ` projection onto `roQueryArm`),
     plus exact preservation under `reSampC (pqBaseSampFn w hw0)`.
3. **End-to-end `IsQueryBoundP` bounds on `R.eval` (§3):**
   - `q_prim ≤ primQueryBudget S b` for both reductions via `CostedReduction.queryBound_eval`.
   - `q_dec ≤ hndlKemDecQueryBudget S b` on `hndlKemCcaClampedRed.eval` (unconditionally for every
     adversary `A`, via `vRemChal st` potential induction).
   - `q_prf ≤ hndlHkdfPrfQueryBudget S b` on `hndlHkdfPrfActiveRed.eval` (unconditionally for every
     adversary `A`, via `vRemChal st` potential induction).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open _root_.ReductionDsl (AtomicBaseUnif AtomicPureOp AtomicSort Comp CostedReduction Env Expr FinT
  Iface Ops PB PTag PU32 Sig Ty UniformSamplerTag Var atomicSig bits bundleT drKeyT handlerImpl hdrT
  isGameQuery iterM keyIndQT keyIndRT keyIndQenc pqAtomicOps pqAtomicSig pqKeyIndCodec sidT)
open _root_.SignalPqxdh (Bytes KeyIndQuery QueryBudget Setup SetupFits32 isPrimQuery keyIndSpec
  kyberCtLen kyberPkLen primQueryBudget)
open _root_.SignalPqxdh.Costed (ChallengerOracle pqAuthChalIface)
open _root_.MainSecurity.RAMBound (ramQueryIOK ramTime ramTime0 ramTimeK)
open _root_.SignalPqxdh.Security.RAM (keyIndGame pqxdhRAMTime pqxdhRAMTimeSplit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreKSimBase (dispatchKeyIndQ_eval)
open _root_.SignalPqxdh.Hndl (hkdfPrfSpec hndlHkdfPrfQueryBudget hndlKemDecQueryBudget kemCcaSpec)
open Computational.Proofs.MainSecurity.BitCodecProofs (encode_bitVec_length encode_prod_length)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (iterM_succ_right)
open Computational.Proofs.WordRAM.Compile.CompileSim (GuardedQueriesWithin compQFit
  wireEval_queriesWithin)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_query_inr_subset
  mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.NatRangeCut (wireEval_rename)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queries_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)
open Computational.Proofs.WordRAM.DslBitCodecProofs (encode_nat_length_le)
open Computational.Proofs.WordRAM.Form1.ByteRange (sEnc_pbytes_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (stepCostBudgetRAM_decomp
  stepCostBudgetSplitRAM_decomp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (canonSpace)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (pqCanonQFix pqCanonQKind pqCanonTSplit
  pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt (canonSpace_lt_two_pow_w_of_ramWidthOK)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqSigDdhQueryXTight (bytes_encode_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (pqxdhRAMTimeMin)
open Computational.Proofs.SignalPqxdh.AtomicLift (compRename exprRename)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (dispatchKeyIndQ
  wkRen1)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.Wire (pqHkdfPrfIface pqKemCcaIface)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.CompileShared (hndlHkdfPrfNativeAns
  hndlKemCcaNativeAns)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveProgs (HExt acceptCoreC activeMId activeMOn
  activeMOpk activeMRecv activeMSend activeMSpk bindV buPqspkB caseOptV compConstsLe corruptIKArm
  ctrlGroupT ctrsT deriveRealHkdfC eFinVal evalSlotKdfPrfC exprConstsLe genChalSlotsC
  genNormalSlotsC genOPKArm genSpkArm guardOnline hdKemCt hkdfPrfDecPlug hkdfPrfInitPlug
  hndlFinishC hndlHkdfPrfActiveRed hndlHkdfPrfActiveRed_constsLe hndlHkdfPrfHandleC
  hndlHkdfPrfInitC hndlKemCcaHandleC hndlMaxConst hndlStateT incOnCtrl incOnState initPrinArm
  initiateCoreC kemCcaDecPlug kemCcaInitPlug letV mkState partnerKeysT prfCacheEntryT qPrim rNone
  registerKeyArm revealDhSecretsArm revealSessionKeyArm revealSpkSkArm roQueryArm sampBool
  sampBytes32 sampDRKey96 sampIndex sampRandom64 sePqSk spkEntryT stCtrl stCtrs stPrfCache
  stRemChal testSessionArm wkV)
open Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveStateBounds (DrKeyLenLe HndlStateInv
  KeyIndQBytesLe PartnerKeysLenLe hndlKemCcaClampedInitC hndlKemCcaClampedRed
  hndlKemCcaClampedRed_constsLe hkdfPrfAnsByteBound_of_native kemCcaAnsByteBound_of_native
  keyIndQ_bytes_le_of_encQ_le vAdv vBStar vChalIn vInitSess vOnCnt vOpks
  vPrfCache vPrins vRecvCnt vRemChal vRespSess vSStar vSecb vSeenTriples vSendCnt vSpkCnt vSpks
  vUsedNoOpk vUsedOpk)

private abbrev PTy := Ty pqAtomicSig
private abbrev PCtx := List PTy
private abbrev HExpr := Expr pqAtomicOps
private abbrev HComp (C : ChallengerOracle) := Comp pqAtomicOps (pqAuthChalIface C)
private abbrev St (S : Setup) := (hndlStateT S).denote
private abbrev CResp (S : Setup) := (keyIndRT : PTy).denote × St S
private abbrev vE {Γ Δ : PCtx} [HExt Γ Δ] {τ : PTy} (v : Var Γ τ) : HExpr Δ τ := ActiveProgs.hv v

/-! ## §1. Syntactic Value-Bound & `compFitsW` Soundness Engine -/

section FitsEngine

/-- Uniform value bound on `pqAtomicSig` values: all `Nat`/`.fin` leaves `≤ M_nat`, all list
lengths `≤ M_len`, and all `pbytes` payloads `≤ M_b` (no `.tbl` or unused sorts). -/
@[expose] def ValB (M_nat M_len M_b : ℕ) : (t : Ty pqAtomicSig) → t.denote → Prop
  | .base (.pbytes _), bs => bs.length ≤ M_b
  | .base (.fin _), k => k.val ≤ M_nat
  | .base .pu32, _ | .base .bv128, _ | .base .bv256, _ | .base .bv512, _ => True
  | .base _, _ => False
  | .unit, _ | .bool, _ => True
  | .nat, n => n ≤ M_nat
  | .opt _, none => True
  | .opt t, some a => ValB M_nat M_len M_b t a
  | .prod t u, (a, b) => ValB M_nat M_len M_b t a ∧ ValB M_nat M_len M_b u b
  | .sum t _, .inl a => ValB M_nat M_len M_b t a
  | .sum _ u, .inr b => ValB M_nat M_len M_b u b
  | .list t, l => l.length ≤ M_len ∧ ∀ x ∈ l, ValB M_nat M_len M_b t x
  | .tbl _, _ => False

/-- Environment-level `ValB`. -/
@[expose] def EnvB (M_nat M_len M_b : ℕ) : {Γ : List (Ty pqAtomicSig)} → Env Γ → Prop
  | [], .nil => True
  | t :: _, .cons v ρ => ValB M_nat M_len M_b t v ∧ EnvB M_nat M_len M_b ρ

theorem EnvB.nil {N L B : ℕ} : EnvB N L B .nil := trivial

theorem EnvB.cons {N L B : ℕ} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    {v : t.denote} {ρ : Env Γ} (hv : ValB N L B t v) (hρ : EnvB N L B ρ) :
    EnvB N L B (.cons v ρ) := ⟨hv, hρ⟩

theorem ValB.mono {N₁ N₂ L₁ L₂ B₁ B₂ : ℕ} (hN : N₁ ≤ N₂) (hL : L₁ ≤ L₂) (hB : B₁ ≤ B₂) :
    ∀ {t : Ty pqAtomicSig} {v : t.denote}, ValB N₁ L₁ B₁ t v → ValB N₂ L₂ B₂ t v := by
  intro t
  induction t with
  | base s =>
      cases s <;> intro v h
      all_goals first | exact le_trans h hB | exact le_trans h hN | exact trivial | exact h
  | unit | bool => intro _ _; exact trivial
  | nat => intro _ h; exact le_trans h hN
  | opt _ ih => intro v h; cases v with | none => trivial | some a => exact ih h
  | prod _ _ iht ihu => intro _ h; exact ⟨iht h.1, ihu h.2⟩
  | sum _ _ iht ihu => intro v h; cases v with | inl a => exact iht h | inr b => exact ihu h
  | list _ ih => intro _ h; exact ⟨le_trans h.1 hL, fun x hx => ih (h.2 x hx)⟩
  | tbl _ => intro _ h; exact h

theorem EnvB.mono {N₁ N₂ L₁ L₂ B₁ B₂ : ℕ} (hN : N₁ ≤ N₂) (hL : L₁ ≤ L₂) (hB : B₁ ≤ B₂) :
    ∀ {Γ : List (Ty pqAtomicSig)} {ρ : Env Γ}, EnvB N₁ L₁ B₁ ρ → EnvB N₂ L₂ B₂ ρ
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, h => ⟨ValB.mono hN hL hB h.1, EnvB.mono hN hL hB h.2⟩

theorem EnvB.get {N L B : ℕ} :
    ∀ {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} {ρ : Env Γ} (v : Var Γ t),
      EnvB N L B ρ → ValB N L B t (ρ.get v)
  | _ :: _, _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ _, .succ v, h => EnvB.get v h.2

private theorem bits_le_succ (n : ℕ) : bits n ≤ n + 1 := by
  unfold bits; have := Nat.log_le_self 2 n; omega

private theorem bits_le_w_of_fits {w x : ℕ} (hw : 1 ≤ w) (hx : Fits w x) : bits x ≤ w := by
  unfold bits
  by_cases h0 : x = 0
  · subst h0; simp; omega
  · have := (Nat.log_lt_iff_lt_pow (by decide) h0).mpr hx; omega

private theorem fits_of_le {w a b : ℕ} (hle : a ≤ b) (hb : Fits w b) : Fits w a :=
  lt_of_le_of_lt hle hb

private theorem valFitsW_of_valB {w N L B : ℕ} (hw : 64 ≤ w)
    (hN : Fits w (2 * N + 4)) (hL : Fits w L) (hB : Fits w (9 * B + 1)) :
    ∀ {t : Ty pqAtomicSig} {v : t.denote}, ValB N L B t v → ValFitsW w sEnc t v := by
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hbv : ∀ {b : pqAtomicSig.Base} {x : pqAtomicSig.den b} {k : ℕ},
      (sEnc (S := pqAtomicSig) b x).length = k → k < 2 ^ 64 → ValFitsW w sEnc (.base b) x :=
    fun h hk => by dsimp only [ValFitsW]; rw [h]; exact lt_of_lt_of_le hk h2pow64
  intro t
  induction t with
  | base s =>
      cases s with
      | pbytes m =>
          intro bs h; dsimp only [ValB] at h; dsimp only [ValFitsW]
          rw [sEnc_pbytes_length m bs]; unfold Fits at hB ⊢; omega
      | fin n =>
          intro k h; dsimp only [ValB] at h; dsimp only [ValFitsW]
          have h1 : (sEnc (S := pqAtomicSig) (.fin n) k).length ≤ 2 * bits k.val + 2 :=
            encode_nat_length_le k.val
          have := bits_le_succ k.val; unfold Fits at hN ⊢; omega
      | pu32 => intro x _; exact hbv (encode_bitVec_length x.toBitVec) (by decide)
      | bv128 => intro x _; exact hbv (encode_bitVec_length x) (by decide)
      | bv256 => intro x _; exact hbv (encode_bitVec_length x) (by decide)
      | bv512 => intro x _; exact hbv (encode_bitVec_length x) (by decide)
      | _ => intro _ h; exact h.elim
  | unit | bool => intro _ _; exact trivial
  | nat => intro _ h; exact fits_of_le (Nat.le_trans h (by omega)) hN
  | opt _ ih => intro v h; cases v with | none => trivial | some a => exact ih h
  | prod _ _ iht ihu => intro _ h; exact ⟨iht h.1, ihu h.2⟩
  | sum _ _ iht ihu => intro v h; cases v with | inl a => exact iht h | inr b => exact ihu h
  | list _ ih =>
      intro _ h; exact ⟨by unfold Fits at hL ⊢; have := h.1; omega, fun x hx => ih (h.2 x hx)⟩
  | tbl _ => intro _ h; exact h.elim

@[expose] def isNatOne {Γ : List (Ty pqAtomicSig)} :
    {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, .nat 1 => true
  | _, _ => false

private theorem isNatOne_spec {Γ : PCtx} {t : PTy} (e : HExpr Γ t) (h : isNatOne e = true) :
    ∃ (heq : t = .nat), heq ▸ e = .nat 1 := by
  cases e with
  | nat k => cases k with | zero => simp [isNatOne] at h | succ m => cases m with | zero => exact ⟨rfl, rfl⟩ | succ _ => simp [isNatOne] at h
  | _ => simp [isNatOne] at h

private theorem isNatOne_rename {Γ Δ : PCtx} {t : PTy} (e : HExpr Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    isNatOne (exprRename ξ e) = isNatOne e := by
  cases e with
  | nat k => cases k with | zero => rfl | succ m => cases m <;> rfl
  | _ => rfl

/-- Syntactic shape checker for `Expr pqAtomicOps` (independent of symbolic `S, b`):
- `cmpMode = true`: inside a `.lt` / `.eqN` comparison, allowing `.mulK`, `.add` (up to `dAdd`),
  and `.pbytesLen` (output is `.bool`, no value escape).
- `cmpMode = false`: value-producing mode, allowing at most `dAdd` `+ 1` increments, `dCat`
  doublings of `pbytes` length (`≤ 2 ^ dCat * B`), and `dCons` `.cons` increments (`≤ L + dCons`). -/
@[expose] def exprSafeB (cmpMode : Bool) (dAdd dCat dCons : ℕ) :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} → Expr pqAtomicOps Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .add a b =>
      if cmpMode then
        decide (0 < dAdd) && exprSafeB true (dAdd - 1) dCat dCons a &&
          exprSafeB false 0 dCat dCons b
      else
        isNatOne b && decide (0 < dAdd) && exprSafeB false (dAdd - 1) dCat dCons a
  | _, _, .sub a b => exprSafeB false 0 dCat dCons a && exprSafeB false 0 dCat dCons b
  | _, _, .mulK _ a => cmpMode && exprSafeB false 0 dCat dCons a
  | _, _, .divK _ _ | _, _, .modK _ _ => false
  | _, _, .lt a b | _, _, .eqN a b => exprSafeB true 2 5 0 a && exprSafeB true 2 5 0 b
  | _, _, .not a => exprSafeB false 0 5 0 a
  | _, _, .and a b => exprSafeB false 0 5 0 a && exprSafeB false 0 5 0 b
  | _, _, .ite c a b =>
      exprSafeB false 0 5 0 c && exprSafeB cmpMode dAdd dCat dCons a &&
        exprSafeB cmpMode dAdd dCat dCons b
  | _, _, .pair a b => exprSafeB cmpMode dAdd dCat dCons a && exprSafeB cmpMode dAdd dCat dCons b
  | _, _, .fst a | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a =>
      exprSafeB cmpMode dAdd dCat dCons a
  | _, _, .len a => exprSafeB false 0 0 dCons a
  | _, _, .caseOpt e n s =>
      exprSafeB false 0 0 0 e && exprSafeB cmpMode dAdd dCat dCons n &&
        exprSafeB cmpMode dAdd dCat dCons s
  | _, _, .caseSum e l r =>
      exprSafeB false 0 0 0 e && exprSafeB cmpMode dAdd dCat dCons l &&
        exprSafeB cmpMode dAdd dCat dCons r
  | _, _, .letE e b => exprSafeB false 0 0 0 e && exprSafeB cmpMode dAdd dCat dCons b
  | _, _, .op o a =>
      match o with
      | .pbytesLit _ v => decide (v.length ≤ 32) && exprSafeB false 0 0 0 a
      | .pbytesWiden _ _ => exprSafeB false 0 dCat 0 a
      | .pbytesCons _ _ => decide (0 < dCat) && exprSafeB false 0 (dCat - 1) 0 a
      | .pbytesCat _ _ => decide (0 < dCat) && exprSafeB false 0 (dCat - 1) 0 a
      | .pbytesLen _ => cmpMode && exprSafeB false 0 5 0 a
      | .pbytesEq _ _ => exprSafeB false 0 5 0 a
      | .pu32Eq | .finEq _ | .pu32OfNat | .finVal _ | .bv256ToPbytes32 =>
          exprSafeB false 0 0 0 a
      | .pbytesToBv256 => exprSafeB false 0 5 0 a
      | _ => false
  | _, _, .cons x l =>
      decide (0 < dCons) && exprSafeB false 0 0 0 x && exprSafeB false 0 0 (dCons - 1) l
  | _, _, .take n l => exprSafeB false 0 0 0 n && exprSafeB false 0 0 dCons l
  | _, _, .findB _ l p | _, _, .anyB _ l p =>
      exprSafeB false 0 0 0 l && exprSafeB false 0 5 0 p
  | _, _, .mapB _ l f => exprSafeB false 0 0 0 l && exprSafeB false 0 0 0 f
  | _, _, .foldrB _ l z f =>
      exprSafeB false 0 0 0 l && exprSafeB false 0 0 0 z && exprSafeB false 0 0 0 f
  | _, _, .appendL _ _ _ | _, _, .tconst _ | _, _, .tget _ _ | _, _, .tset _ _ _ => false

/-- Ambient arithmetic headroom hypothesis for `exprSafeB` soundness. -/
structure FitsCtx (w M_c N L B : ℕ) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  h1Mc : 1 ≤ M_c
  h32B : 32 ≤ B
  hMcN : M_c ≤ N
  hLN : L + 1 ≤ N
  hQuad : Fits w (M_c * N + 2 * N + 32 * B + 2)
  hN2 : Fits w (2 * N + 4)
  hL1 : Fits w (L + 1)
  hB32 : Fits w (9 * (32 * B) + 1)
  hOpIo : Fits w (opFitsK * w * (4 * B + 20))

private theorem fitsCtx_mono {w M_c N₁ N₂ L₁ L₂ B₁ B₂ : ℕ}
    (ctx : FitsCtx w M_c N₂ L₂ B₂) (h32 : 32 ≤ B₁) (hMc : M_c ≤ N₁) (hLN : L₁ + 1 ≤ N₁)
    (hN : N₁ ≤ N₂) (hL : L₁ ≤ L₂) (hB : B₁ ≤ B₂) : FitsCtx w M_c N₁ L₁ B₁ where
  hw64 := ctx.hw64; hw192 := ctx.hw192; h1Mc := ctx.h1Mc
  h32B := h32; hMcN := hMc; hLN := hLN
  hQuad := fits_of_le (by have := Nat.mul_le_mul_left M_c hN; omega) ctx.hQuad
  hN2 := fits_of_le (by omega) ctx.hN2
  hL1 := fits_of_le (by omega) ctx.hL1
  hB32 := fits_of_le (by omega) ctx.hB32
  hOpIo := fits_of_le (Nat.mul_le_mul_left (opFitsK * w) (by omega)) ctx.hOpIo

private def exprOutN (M_c N B : ℕ) (cmpMode : Bool) (dAdd : ℕ) : ℕ :=
  if cmpMode then M_c * N + dAdd * N + 32 * B else N + dAdd

private theorem le_exprOutN {M_c N B : ℕ} (h1 : 1 ≤ M_c) (cmpMode : Bool) (dAdd : ℕ) :
    N ≤ exprOutN M_c N B cmpMode dAdd := by
  cases cmpMode <;> simp only [exprOutN, Bool.false_eq_true, ↓reduceIte]
  · omega
  · have := Nat.le_mul_of_pos_left N h1; omega

private def opSafeInput (N L B : ℕ) (cmpMode : Bool) (dCat : ℕ) :
    (o : AtomicPureOp) → (pqAtomicOps.dom o).denote → Prop
  | .pbytesLit _ v, _ => v.length ≤ 32
  | .pbytesWiden _ _, x => ValB N L (2 ^ dCat * B) _ x
  | .pbytesCons _ _, x | .pbytesCat _ _, x => 0 < dCat ∧ ValB N L (2 ^ (dCat - 1) * B) _ x
  | .pbytesLen _, x => cmpMode = true ∧ ValB N L (32 * B) _ x
  | .pbytesEq _ _, x | .pbytesToBv256, x => ValB N L (32 * B) _ x
  | .pu32Eq, x | .finEq _, x | .pu32OfNat, x | .finVal _, x | .bv256ToPbytes32, x =>
      ValB N L B _ x
  | _, _ => False

local macro "op_io" : tactic =>
  `(tactic| dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod,
      AtomicPureOp.eval, Ty.io, pqAtomicSig, atomicSig, AtomicSort.io] <;>
    (try simp only [List.length_cons, List.length_append]) <;> omega)

private theorem op_fits_of_safe {w M_c N L B : ℕ} (ctx : FitsCtx w M_c N L B)
    (cmpMode : Bool) (dAdd dCat : ℕ) (hdC : dCat ≤ 5)
    (o : AtomicPureOp) (x : (pqAtomicOps.dom o).denote)
    (hSafe : opSafeInput N L B cmpMode dCat o x) :
    ValFitsW w sEnc (pqAtomicOps.cod o) (pqAtomicOps.eval o x) ∧
    Fits w (opFitsK * w * (pqAtomicOps.ioW o x + 1)) ∧
    ValB (exprOutN M_c N B cmpMode dAdd) L (2 ^ dCat * B)
      (pqAtomicOps.cod o) (pqAtomicOps.eval o x) := by
  have hPowB : 2 ^ dCat * B ≤ 32 * B := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide) hdC)
  have h2pow64 : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) ctx.hw64
  have hIo : ∀ n, n + 1 ≤ 4 * B + 20 → Fits w (opFitsK * w * (n + 1)) := fun n hn =>
    fits_of_le (Nat.mul_le_mul_left (opFitsK * w) hn) ctx.hOpIo
  have hPbFits : ∀ m (bs : Bytes), bs.length ≤ 32 * B → ValFitsW w sEnc (PB m) bs := fun m bs h => by
    dsimp only [ValFitsW]; rw [sEnc_pbytes_length m bs]; exact fits_of_le (by omega) ctx.hB32
  have hPowSplit : 0 < dCat → 2 ^ dCat = 2 ^ (dCat - 1) + 2 ^ (dCat - 1) := fun h => by
    cases dCat with | zero => omega | succ k => rw [Nat.pow_succ, Nat.mul_two]; rfl
  have hBitsDiv0 : ∀ k, k ≤ N → bits k / 256 = 0 := fun k hk => by
    have hb := bits_le_w_of_fits (x := k) (by have := ctx.hw64; omega) (fits_of_le (by omega) ctx.hN2)
    have := ctx.hw192; omega
  have hB32N : Fits w (32 * B) := fits_of_le (by omega) ctx.hB32
  have h32 := ctx.h32B
  cases o with
  | pbytesLit m v =>
      have hvB : v.length ≤ 2 ^ dCat * B :=
        le_trans hSafe (le_trans h32 (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat)))
      exact ⟨hPbFits m v (le_trans hvB hPowB), hIo _ (by op_io), hvB⟩
  | pbytesWiden m d =>
      have h32x : x.length ≤ 32 * B := le_trans hSafe hPowB
      exact ⟨hPbFits (m + d) x h32x, hIo _ (by op_io), hSafe⟩
  | pbytesCons b m =>
      obtain ⟨hd0, hx⟩ := hSafe; dsimp only [ValB] at hx
      have hlen : (b :: x).length ≤ 2 ^ dCat * B := by
        rw [List.length_cons, hPowSplit hd0, Nat.add_mul]
        have := Nat.mul_pos (Nat.two_pow_pos (dCat - 1)) (by omega : 0 < B); omega
      have hx1 : x.length + 1 ≤ 32 * B := le_trans (by simpa using hlen) hPowB
      exact ⟨hPbFits (m + 1) (b :: x) (le_trans hlen hPowB), hIo _ (by op_io), hlen⟩
  | pbytesCat m n =>
      obtain ⟨hd0, hx1, hx2⟩ := hSafe; dsimp only [ValB] at hx1 hx2
      have hlen : (x.1 ++ x.2).length ≤ 2 ^ dCat * B := by
        rw [List.length_append, hPowSplit hd0, Nat.add_mul]; omega
      have h16 : 2 ^ (dCat - 1) ≤ 16 := Nat.pow_le_pow_right (by decide) (by omega : dCat - 1 ≤ 4)
      have := le_trans hx1 (Nat.mul_le_mul_right B h16); have := le_trans hx2 (Nat.mul_le_mul_right B h16)
      exact ⟨hPbFits (m + n) (x.1 ++ x.2) (le_trans hlen hPowB), hIo _ (by op_io), hlen⟩
  | pbytesLen m =>
      obtain ⟨rfl, hx⟩ := hSafe; dsimp only [ValB] at hx
      have hbl0 : bits x.length / 256 = 0 := by
        have := bits_le_w_of_fits (x := x.length) (by have := ctx.hw64; omega) (fits_of_le hx hB32N)
        have := ctx.hw192; omega
      exact ⟨fits_of_le hx hB32N, hIo _ (by op_io),
        by change x.length ≤ exprOutN M_c N B true dAdd; simp only [exprOutN, ↓reduceIte]; omega⟩
  | pbytesEq _ _ =>
      obtain ⟨hx1, hx2⟩ := hSafe; dsimp only [ValB] at hx1 hx2
      exact ⟨trivial, hIo _ (by op_io), trivial⟩
  | pu32Eq => exact ⟨trivial, hIo _ (by op_io), trivial⟩
  | finEq _ =>
      obtain ⟨hx1, hx2⟩ := hSafe; dsimp only [ValB] at hx1 hx2
      have := hBitsDiv0 x.1.val hx1; have := hBitsDiv0 x.2.val hx2
      exact ⟨trivial, hIo _ (by op_io), trivial⟩
  | pu32OfNat =>
      have := hBitsDiv0 x hSafe
      refine ⟨?_, hIo _ (by op_io), trivial⟩
      dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
      rw [show (sEnc (S := pqAtomicSig) .pu32 (UInt32.ofNat x)).length = 32 from
        encode_bitVec_length (UInt32.ofNat x).toBitVec]
      exact lt_of_lt_of_le (by decide : 32 < 2 ^ 64) h2pow64
  | finVal _ =>
      change x.val ≤ N at hSafe
      have := hBitsDiv0 x.val hSafe
      exact ⟨fits_of_le (by dsimp only [pqAtomicOps, AtomicPureOp.eval]; omega) ctx.hN2,
        hIo _ (by op_io), le_trans hSafe (le_exprOutN ctx.h1Mc cmpMode dAdd)⟩
  | bv256ToPbytes32 =>
      have hlen : (SignalPqxdh.word256ToBytes x).length = 32 := by simp [SignalPqxdh.word256ToBytes]
      have h32B : 32 ≤ 2 ^ dCat * B := le_trans h32 (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dCat))
      exact ⟨hPbFits 32 _ (le_trans (le_of_eq hlen) (le_trans h32B hPowB)), hIo _ (by
        dsimp only [Ops.ioW, pqAtomicOps, AtomicPureOp.dom, AtomicPureOp.cod, AtomicPureOp.eval,
          Ty.io, pqAtomicSig, atomicSig, AtomicSort.io]; rw [hlen]; omega),
        by change (SignalPqxdh.word256ToBytes x).length ≤ _; omega⟩
  | pbytesToBv256 =>
      have hx : x.length ≤ 32 * B := hSafe
      refine ⟨?_, hIo _ (by op_io), trivial⟩
      dsimp only [pqAtomicOps, AtomicPureOp.cod, AtomicPureOp.eval, ValFitsW]
      change (sEnc (S := pqAtomicSig) .bv256 (pqAtomicOps.eval .pbytesToBv256 x)).length < 2 ^ w
      rw [show (sEnc (S := pqAtomicSig) .bv256 _).length = 256 from encode_bitVec_length _]
      exact lt_of_lt_of_le (by decide : 256 < 2 ^ 64) h2pow64
  | _ => exact hSafe.elim

private theorem foldr_valB {α β : Type} (P : α → Prop) (Q : β → Prop) (f : α → β → β)
    (hf : ∀ a b, P a → Q b → Q (f a b)) :
    ∀ (l : List α) (z : β), (∀ a ∈ l, P a) → Q z → Q (l.foldr f z)
  | [], _, _, hz => hz
  | a :: l, z, hall, hz =>
      hf a _ (hall a List.mem_cons_self)
        (foldr_valB P Q f hf l z (fun x hx => hall x (List.mem_cons_of_mem _ hx)) hz)

private theorem exprSafeB_sound {w M_c N L B : ℕ} (ctx : FitsCtx w M_c N L B) :
    ∀ {Γ : PCtx} {t : PTy} (e : HExpr Γ t) (cmpMode : Bool) (dAdd dCat dCons : ℕ),
      dAdd ≤ 2 ∧ dCat ≤ 5 ∧ dCons ≤ 1 → exprSafeB cmpMode dAdd dCat dCons e = true →
      exprConstsLe M_c e → ∀ {ρ : Env Γ}, EnvB N L B ρ →
        exprFitsW w sEnc e ρ ∧
        ValB (exprOutN M_c N B cmpMode dAdd) (L + dCons) (2 ^ dCat * B) t (e.eval ρ) := by
  have hLift : ∀ {t : PTy} {v : t.denote} (c : Bool) (dA dC dL : ℕ),
      ValB N L B t v → ValB (exprOutN M_c N B c dA) (L + dL) (2 ^ dC * B) t v :=
    fun c dA dC dL h => ValB.mono (le_exprOutN ctx.h1Mc c dA) (Nat.le_add_right L dL)
      (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dC)) h
  have hVal0 : ∀ {t : PTy} {v : t.denote},
      ValB (exprOutN M_c N B false 0) (L + 0) (2 ^ 0 * B) t v → ValB N L B t v :=
    fun h => by simpa [exprOutN] using h
  have hKFit : ∀ {K}, K ≤ M_c → Fits w K := fun h =>
    fits_of_le (by have := ctx.hMcN; omega) ctx.hN2
  intro Γ t e
  induction e with
  | var v => intro c dA dC dL _ _ _ _ hρ; exact ⟨trivial, hLift c dA dC dL (EnvB.get v hρ)⟩
  | unit | bool _ | none => intro _ _ _ _ _ _ _ _ _; exact ⟨trivial, trivial⟩
  | nil => intro _ _ _ _ _ _ _ _ _; exact ⟨trivial, Nat.zero_le _, fun _ h => nomatch h⟩
  | nat k =>
      intro c dA _ _ _ _ hk _ _
      have hkN : k ≤ N := le_trans hk ctx.hMcN
      exact ⟨fits_of_le (by omega) ctx.hN2, le_trans hkN (le_exprOutN ctx.h1Mc c dA)⟩
  | add a b iha ihb =>
      intro c dA dC dL hd hs hc ρ hρ
      cases c with
      | true =>
          simp only [exprSafeB, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨hfa, hva⟩ := iha true (dA - 1) dC dL ⟨by omega, hd.2⟩ hs.1.2 hc.1 hρ
          obtain ⟨hfb, hvb⟩ := ihb false 0 dC dL ⟨by omega, hd.2⟩ hs.2 hc.2 hρ
          have hva' : a.eval ρ ≤ M_c * N + (dA - 1) * N + 32 * B := by simpa [ValB, exprOutN] using hva
          have hvb' : b.eval ρ ≤ N := by simpa [ValB, exprOutN] using hvb
          have hdEq : (dA - 1) * N + N = dA * N := by cases dA with | zero => omega | succ _ => simp [Nat.succ_mul]
          have hsum : a.eval ρ + b.eval ρ ≤ M_c * N + dA * N + 32 * B := by
            have h1 := Nat.add_le_add hva' hvb'
            rwa [show M_c * N + (dA - 1) * N + 32 * B + N = M_c * N + dA * N + 32 * B by
              rw [Nat.add_right_comm _ (32 * B) N, Nat.add_assoc (M_c * N), hdEq]] at h1
          have hmul : dA * N ≤ 2 * N := Nat.mul_le_mul_right N hd.1
          exact ⟨⟨hfa, hfb, fits_of_le (le_trans hsum (by omega)) ctx.hQuad⟩, hsum⟩
      | false =>
          simp only [exprSafeB, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨_, rfl⟩ := isNatOne_spec b hs.1.1
          obtain ⟨hfa, hva⟩ := iha false (dA - 1) dC dL ⟨by omega, hd.2⟩ hs.2 hc.1 hρ
          have hva' : (a.eval ρ : ℕ) ≤ N + (dA - 1) := by simpa [ValB, exprOutN] using hva
          dsimp only [exprFitsW, Expr.eval, ValB, exprOutN]
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨hfa, fits_of_le (by have := ctx.h1Mc; have := ctx.hMcN; omega) ctx.hN2,
            fits_of_le (Nat.le_trans (Nat.add_le_add_right hva' 1)
              (show N + (dA - 1) + 1 ≤ 2 * N + 4 by have := hd.1; have := hs.1.2; omega)) ctx.hN2⟩,
            Nat.le_trans (Nat.add_le_add_right hva' 1)
              (show N + (dA - 1) + 1 ≤ N + dA by rw [Nat.add_assoc, Nat.sub_add_cancel hs.1.2])⟩
  | sub a b iha ihb =>
      intro c dA dC dL hd hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfa, hva⟩ := iha false 0 dC dL ⟨by omega, hd.2⟩ hs.1 hc.1 hρ
      obtain ⟨hfb, _⟩ := ihb false 0 dC dL ⟨by omega, hd.2⟩ hs.2 hc.2 hρ
      have hva' : a.eval ρ ≤ N := by simpa [ValB, exprOutN] using hva
      exact ⟨⟨hfa, hfb⟩, le_trans (le_trans (Nat.sub_le _ _) hva') (le_exprOutN ctx.h1Mc c dA)⟩
  | mulK k a iha =>
      intro c dA dC dL hd hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true] at hs; obtain ⟨rfl, hsa⟩ := hs
      obtain ⟨hfa, hva⟩ := iha false 0 dC dL ⟨by omega, hd.2⟩ hsa hc.2 hρ
      have hva' : a.eval ρ ≤ N := by simpa [ValB, exprOutN] using hva
      have hkN : k ≤ N := le_trans hc.1 ctx.hMcN
      have hprod : k * a.eval ρ ≤ M_c * N := Nat.mul_le_mul hc.1 hva'
      refine ⟨⟨fits_of_le (by omega) ctx.hN2, hfa, fits_of_le (by omega) ctx.hQuad⟩, ?_⟩
      change k * a.eval ρ ≤ exprOutN M_c N B true dA; simp only [exprOutN, ↓reduceIte]; omega
  | divK _ _ | modK _ _ | appendL _ _ _ | tconst _ | tget _ _ | tset _ _ _ =>
      intro _ _ _ _ _ hs; simp [exprSafeB] at hs
  | lt _ _ iha ihb | eqN _ _ iha ihb =>
      intro _ _ _ _ _ hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      exact ⟨⟨(iha true 2 5 0 (by decide) hs.1 hc.1 hρ).1,
        (ihb true 2 5 0 (by decide) hs.2 hc.2 hρ).1⟩, trivial⟩
  | not _ iha =>
      intro _ _ _ _ _ hs hc ρ hρ
      exact ⟨(iha false 0 5 0 (by decide) hs hc hρ).1, trivial⟩
  | and _ _ iha ihb =>
      intro _ _ _ _ _ hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      exact ⟨⟨(iha false 0 5 0 (by decide) hs.1 hc.1 hρ).1,
        (ihb false 0 5 0 (by decide) hs.2 hc.2 hρ).1⟩, trivial⟩
  | ite c _ _ ihc iha ihb =>
      intro cm dA dC dL hd hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      have hfc := (ihc false 0 5 0 (by decide) hs.1.1 hc.1 hρ).1
      cases hcv : c.eval ρ with
      | false =>
          obtain ⟨hfb, hvb⟩ := ihb cm dA dC dL hd hs.2 hc.2.2 hρ
          exact ⟨⟨hfc, by simp [hcv, hfb]⟩, by simp [Expr.eval, hcv, hvb]⟩
      | true =>
          obtain ⟨hfa, hva⟩ := iha cm dA dC dL hd hs.1.2 hc.2.1 hρ
          exact ⟨⟨hfc, by simp [hcv, hfa]⟩, by simp [Expr.eval, hcv, hva]⟩
  | pair _ _ iha ihb =>
      intro cm dA dC dL hd hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfa, hva⟩ := iha cm dA dC dL hd hs.1 hc.1 hρ
      obtain ⟨hfb, hvb⟩ := ihb cm dA dC dL hd hs.2 hc.2 hρ
      exact ⟨⟨hfa, hfb⟩, ⟨hva, hvb⟩⟩
  | fst _ iha =>
      intro cm dA dC dL hd hs hc ρ hρ; exact let ⟨hf, hv⟩ := iha cm dA dC dL hd hs hc hρ; ⟨hf, hv.1⟩
  | snd _ iha =>
      intro cm dA dC dL hd hs hc ρ hρ; exact let ⟨hf, hv⟩ := iha cm dA dC dL hd hs hc hρ; ⟨hf, hv.2⟩
  | inl _ iha | inr _ iha | some _ iha =>
      intro cm dA dC dL hd hs hc ρ hρ; exact iha cm dA dC dL hd hs hc hρ
  | len a iha =>
      intro cm dA _ dL hd hs hc ρ hρ
      obtain ⟨hfa, hva⟩ := iha false 0 0 dL ⟨by omega, by omega, hd.2.2⟩ hs hc hρ
      exact ⟨hfa, le_trans (le_trans hva.1 (by have := ctx.hLN; have := hd.2.2; omega : L + dL ≤ N))
        (le_exprOutN ctx.h1Mc cm dA)⟩
  | caseOpt e _ _ ihe ihn ihs =>
      intro cm dA dC dL hd hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfe, hve⟩ := ihe false 0 0 0 (by decide) hs.1.1 hc.1 hρ
      dsimp only [exprFitsW, Expr.eval]
      cases hev : e.eval ρ with
      | none => exact let ⟨hf, hv⟩ := ihn cm dA dC dL hd hs.1.2 hc.2.1 hρ; ⟨⟨hfe, hf⟩, hv⟩
      | some _ =>
          rw [hev] at hve
          exact let ⟨hf, hv⟩ := ihs cm dA dC dL hd hs.2 hc.2.2 (EnvB.cons (hVal0 hve) hρ); ⟨⟨hfe, hf⟩, hv⟩
  | caseSum e _ _ ihe ihl ihr =>
      intro cm dA dC dL hd hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfe, hve⟩ := ihe false 0 0 0 (by decide) hs.1.1 hc.1 hρ
      dsimp only [exprFitsW, Expr.eval]
      cases hev : e.eval ρ with
      | inl _ =>
          rw [hev] at hve
          exact let ⟨hf, hv⟩ := ihl cm dA dC dL hd hs.1.2 hc.2.1 (EnvB.cons (hVal0 hve) hρ); ⟨⟨hfe, hf⟩, hv⟩
      | inr _ =>
          rw [hev] at hve
          exact let ⟨hf, hv⟩ := ihr cm dA dC dL hd hs.2 hc.2.2 (EnvB.cons (hVal0 hve) hρ); ⟨⟨hfe, hf⟩, hv⟩
  | letE _ _ ihe ihb =>
      intro cm dA dC dL hd hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfe, hve⟩ := ihe false 0 0 0 (by decide) hs.1 hc.1 hρ
      exact let ⟨hf, hv⟩ := ihb cm dA dC dL hd hs.2 hc.2 (EnvB.cons (hVal0 hve) hρ); ⟨⟨hfe, hf⟩, hv⟩
  | op o a iha =>
      intro cm dA dC dL hd hs hc ρ hρ
      have hFin : exprFitsW w sEnc a ρ → opSafeInput N L B cm dC o (a.eval ρ) →
          exprFitsW w sEnc (.op o a) ρ ∧
            ValB (exprOutN M_c N B cm dA) (L + dL) (2 ^ dC * B) _ ((Expr.op o a).eval ρ) :=
        fun hfa hSafe =>
          let ⟨hvf, hio, hvb⟩ := op_fits_of_safe ctx cm dA dC hd.2.1 o (a.eval ρ) hSafe
          ⟨⟨hfa, hvf, hio⟩, ValB.mono le_rfl (Nat.le_add_right L dL) le_rfl hvb⟩
      cases o with
      | pbytesLit _ _ =>
          simp only [exprSafeB, Bool.and_eq_true, decide_eq_true_eq] at hs
          exact hFin (iha false 0 0 0 (by decide) hs.2 hc hρ).1 hs.1
      | pbytesWiden _ _ =>
          obtain ⟨hfa, hva⟩ := iha false 0 dC 0 ⟨by omega, hd.2.1, by omega⟩ hs hc hρ
          exact hFin hfa (by simpa [opSafeInput, exprOutN] using hva)
      | pbytesCons _ _ | pbytesCat _ _ =>
          simp only [exprSafeB, Bool.and_eq_true, decide_eq_true_eq] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 (dC - 1) 0 ⟨by omega, by omega, by omega⟩ hs.2 hc hρ
          exact hFin hfa ⟨hs.1, by simpa [opSafeInput, exprOutN] using hva⟩
      | pbytesLen _ =>
          simp only [exprSafeB, Bool.and_eq_true] at hs
          obtain ⟨hfa, hva⟩ := iha false 0 5 0 (by decide) hs.2 hc hρ
          exact hFin hfa ⟨hs.1, by simpa [opSafeInput, exprOutN] using hva⟩
      | pbytesEq _ _ | pbytesToBv256 =>
          obtain ⟨hfa, hva⟩ := iha false 0 5 0 (by decide) hs hc hρ
          exact hFin hfa (by simpa [opSafeInput, exprOutN] using hva)
      | pu32Eq | finEq _ | pu32OfNat | finVal _ | bv256ToPbytes32 =>
          obtain ⟨hfa, hva⟩ := iha false 0 0 0 (by decide) hs hc hρ
          exact hFin hfa (hVal0 hva)
      | _ => simp [exprSafeB] at hs
  | cons _ l ihx ihl =>
      intro cm dA dC dL hd hs hc ρ hρ
      simp only [exprSafeB, Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨hfx, hvx⟩ := ihx false 0 0 0 (by decide) hs.1.2 hc.1 hρ
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 (dL - 1) ⟨by omega, by omega, by omega⟩ hs.2 hc.2 hρ
      have hlen : (l.eval ρ).length + 1 ≤ L + dL := by have := hvl.1; omega
      dsimp only [exprFitsW, Expr.eval, ValB]
      refine ⟨⟨hfx, hfl, fits_of_le (by have := hd.2.2; omega) ctx.hL1⟩,
        by rw [List.length_cons]; exact hlen, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hOld
      · exact hLift cm dA dC dL (hVal0 hvx)
      · exact ValB.mono (le_exprOutN ctx.h1Mc cm dA) (by omega : L + (dL - 1) ≤ L + dL)
          (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dC)) (by simpa [exprOutN] using hvl.2 y hOld)
  | take _ _ ihn ihl =>
      intro cm dA dC dL hd hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfn, _⟩ := ihn false 0 0 0 (by decide) hs.1 hc.1 hρ
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 dL ⟨by omega, by omega, hd.2.2⟩ hs.2 hc.2 hρ
      dsimp only [exprFitsW, Expr.eval, ValB]
      exact ⟨⟨hfn, hfl⟩, le_trans (by rw [List.length_take]; exact Nat.min_le_right _ _) hvl.1,
        fun y hy => ValB.mono (le_exprOutN ctx.h1Mc cm dA) le_rfl
          (Nat.le_mul_of_pos_left B (Nat.two_pow_pos dC)) (by simpa [exprOutN] using hvl.2 y (List.mem_of_mem_take hy))⟩
  | findB K l p ihl ihp =>
      intro cm dA dC dL _ hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by decide) hs.1 hc.2.1 hρ
      refine ⟨⟨hKFit hc.1, hfl, fun x hx =>
        (ihp false 0 5 0 (by decide) hs.2 hc.2.2
          (EnvB.cons (hVal0 (hvl.2 x (List.mem_of_mem_take hx))) hρ)).1⟩, ?_⟩
      dsimp only [Expr.eval]
      cases hF : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with
      | none => trivial
      | some x => exact hLift cm dA dC dL (hVal0 (hvl.2 x (List.mem_of_mem_take (List.mem_of_find?_eq_some hF))))
  | anyB K _ _ ihl ihp =>
      intro _ _ _ _ _ hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by decide) hs.1 hc.2.1 hρ
      exact ⟨⟨hKFit hc.1, hfl, fun x hx =>
        (ihp false 0 5 0 (by decide) hs.2 hc.2.2
          (EnvB.cons (hVal0 (hvl.2 x (List.mem_of_mem_take hx))) hρ)).1⟩, trivial⟩
  | mapB K _ _ ihl ihf =>
      intro cm dA dC dL _ hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by decide) hs.1 hc.2.1 hρ
      have hStep := fun (x : _) (hx : x ∈ (_ : List _).take K) =>
        ihf false 0 0 0 (by decide) hs.2 hc.2.2
          (EnvB.cons (hVal0 (hvl.2 x (List.mem_of_mem_take hx))) hρ)
      dsimp only [exprFitsW, Expr.eval, ValB]
      refine ⟨⟨hKFit hc.1, hfl, fun x hx => (hStep x hx).1⟩,
        by rw [List.length_map, List.length_take]; have := hvl.1; omega, fun y hy => ?_⟩
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hLift cm dA dC dL (hVal0 (hStep x hx).2)
  | foldrB K l z f ihl ihz ihf =>
      intro cm dA dC dL _ hs hc ρ hρ; simp only [exprSafeB, Bool.and_eq_true] at hs
      obtain ⟨hfl, hvl⟩ := ihl false 0 0 0 (by decide) hs.1.1 hc.2.1 hρ
      obtain ⟨hfz, hvz⟩ := ihz false 0 0 0 (by decide) hs.1.2 hc.2.2.1 hρ
      have hEl : ∀ x ∈ (l.eval ρ).take K, ValB N L B _ x := fun x hx => hVal0 (hvl.2 x (List.mem_of_mem_take hx))
      have hStep : ∀ x acc, ValB N L B _ x → ValB N L B _ acc →
          exprFitsW w sEnc f (.cons x (.cons acc ρ)) ∧ ValB N L B _ (f.eval (.cons x (.cons acc ρ))) :=
        fun x acc hx hacc =>
          let ⟨h1, h2⟩ := ihf false 0 0 0 (by decide) hs.2 hc.2.2.2 (EnvB.cons hx (EnvB.cons hacc hρ))
          ⟨h1, hVal0 h2⟩
      have hFold : ∀ (ys : List _), (∀ x ∈ ys, ValB N L B _ x) →
          ValB N L B _ (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) :=
        fun ys hys => foldr_valB (ValB N L B _) (ValB N L B _) _
          (fun x acc hx hacc => (hStep x acc hx hacc).2) ys (z.eval ρ) hys (hVal0 hvz)
      exact ⟨⟨hKFit hc.1, hfl, hfz, fun j x hj =>
        (hStep x _ (hEl x (List.mem_of_getElem? hj)) (hFold _ fun y hy => hEl y (List.mem_of_mem_drop hy))).1⟩,
        hLift cm dA dC dL (hFold _ hEl)⟩

/-- Boolean predicate excluding unused `FirstMsgPTag` oracle tags. -/
@[expose] def isValidHndlTagB {C : ChallengerOracle} : (pqAuthChalIface C).Tag → Bool
  | .inl (.inr _) => false
  | _ => true

/-- Sampler index bound predicate (factored out to avoid dependent `match` capture). -/
private def sampTagLe (M : ℕ) : UniformSamplerTag AtomicBaseUnif → Prop
  | .index K => K ≤ M
  | .bool | .base _ => True

/-- Bottom-up syntactic safety/growth analyzer for `Comp pqAtomicOps`:
returns `(ok, hasIter, uN, uL, uC)`:
- when `hasIter = false`, output satisfies `ValB (N + uN) (L + uL) (2 ^ uC * B)`;
- when `hasIter = true`, output satisfies `ValB (N + uN * M_c) (L + uL * M_c) (2 ^ uC * B)`. -/
@[expose] def compSafeB {C : ChallengerOracle} :
    {Γ : List (Ty pqAtomicSig)} → {t : Ty pqAtomicSig} →
      Comp pqAtomicOps (pqAuthChalIface C) Γ t → Bool × Bool × ℕ × ℕ × ℕ
  | _, _, .ret e =>
      if exprSafeB false 0 0 0 e then (true, false, 0, 0, 0)
      else if exprSafeB false 0 1 0 e then (true, false, 0, 0, 1)
      else if exprSafeB false 1 0 1 e then (true, false, 1, 1, 0)
      else (false, false, 0, 0, 0)
  | _, _, .bind c k =>
      let (oc, ic, nc, lc, cc) := compSafeB c
      let (ok, ik, nk, lk, ck) := compSafeB k
      (oc && ok, ic || ik, nc + nk, lc + lk, cc + ck)
  | _, _, .ite b c d =>
      let (oc, ic, nc, lc, cc) := compSafeB c
      let (od, id_, nd, ld, cd) := compSafeB d
      (exprSafeB false 0 5 0 b && oc && od, ic || id_, max nc nd, max lc ld, max cc cd)
  | _, _, .caseOpt e n s =>
      let (on_, in_, nn, ln, cn) := compSafeB n
      let (os, is_, ns, ls, cs) := compSafeB s
      (exprSafeB false 0 0 0 e && on_ && os, in_ || is_, max nn ns, max ln ls, max cn cs)
  | _, _, .caseSum e l r =>
      let (ol, il, nl, ll, cl) := compSafeB l
      let (or_, ir, nr, lr, cr) := compSafeB r
      (exprSafeB false 0 0 0 e && ol && or_, il || ir, max nl nr, max ll lr, max cl cr)
  | _, _, .sample _ e => (exprSafeB false 0 0 0 e, false, 0, 0, 0)
  | _, _, .query g e => (isValidHndlTagB g && exprSafeB false 0 5 0 e, false, 0, 0, 0)
  | _, _, .iter _ e body =>
      let (ob, ib, nb, lb, cb) := compSafeB body
      (exprSafeB false 0 0 0 e && ob && (!ib) && decide (nb ≤ 1) && decide (lb ≤ 1) && decide (cb = 0),
        true, 1, 1, 0)
  | _, _, .findM _ _ _ | _, _, .anyM _ _ _ | _, _, .mapM _ _ _
  | _, _, .consumeFirstM _ _ _ _ | _, _, .foldM _ _ _ _ => (false, false, 0, 0, 0)

private def stepMul (hasIter : Bool) (M_c : ℕ) : ℕ := if hasIter then M_c else 1

private theorem stepMul_le_mc (hasIter : Bool) {M_c : ℕ} (h1 : 1 ≤ M_c) :
    stepMul hasIter M_c ≤ M_c := by cases hasIter <;> simp [stepMul, h1]

private theorem stepMul_or_le_left (i1 i2 : Bool) {M : ℕ} (h1 : 1 ≤ M) :
    stepMul i1 M ≤ stepMul (i1 || i2) M := by cases i1 <;> cases i2 <;> simp [stepMul, h1]

private theorem stepMul_or_le_right (i1 i2 : Bool) {M : ℕ} (h1 : 1 ≤ M) :
    stepMul i2 M ≤ stepMul (i1 || i2) M := by cases i1 <;> cases i2 <;> simp [stepMul, h1]

private theorem compSafeB_uL_le_uN {C : ChallengerOracle} :
    ∀ {Γ : PCtx} {t : PTy} (c : HComp C Γ t), (compSafeB c).2.2.2.1 ≤ (compSafeB c).2.2.1 := by
  intro Γ t c
  induction c with
  | ret _ => dsimp only [compSafeB]; split_ifs <;> decide
  | bind c k ih1 ih2 | ite _ c k ih1 ih2 | caseOpt _ c k ih1 ih2 | caseSum _ c k ih1 ih2 =>
      dsimp only [compSafeB]
      rcases h1 : compSafeB c with ⟨_, _, _, _, _⟩; rcases h2 : compSafeB k with ⟨_, _, _, _, _⟩
      rw [h1] at ih1; rw [h2] at ih2; dsimp only at ih1 ih2 ⊢; omega
  | _ => dsimp only [compSafeB]; decide

private def compSampLe {C : ChallengerOracle} (M : ℕ) : {Γ : PCtx} → {t : PTy} → HComp C Γ t → Prop
  | _, _, .ret _ | _, _, .query _ _ => True
  | _, _, .sample s _ => sampTagLe M s
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compSampLe M c ∧ compSampLe M k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compSampLe M b

private def compNoIdxB {C : ChallengerOracle} : {Γ : PCtx} → {t : PTy} → HComp C Γ t → Bool
  | _, _, .ret _ | _, _, .query _ _ => true
  | _, _, .sample s _ => match s with | .index _ => false | .bool | .base _ => true
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compNoIdxB c && compNoIdxB k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compNoIdxB b

private theorem compSampLe_of_noIdx {C : ChallengerOracle} (M : ℕ) :
    ∀ {Γ : PCtx} {t : PTy} (c : HComp C Γ t), compNoIdxB c = true → compSampLe M c
  | _, _, .ret _, _ | _, _, .query _ _, _ => trivial
  | _, _, .sample s _, h => by cases s <;> simp [compNoIdxB, compSampLe, sampTagLe] at h ⊢
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h => by
      simp only [compNoIdxB, Bool.and_eq_true] at h
      exact ⟨compSampLe_of_noIdx M c h.1, compSampLe_of_noIdx M k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => compSampLe_of_noIdx M b h

private theorem samp_valB {C : ChallengerOracle} {M_c N L B : ℕ} (hMcN : M_c ≤ N)
    (s : (pqAuthChalIface C).smp.Samp) (x : ((pqAuthChalIface C).smp.sDom s).denote)
    (hs : sampTagLe M_c s) :
    ∀ y ∈ support ((pqAuthChalIface C).smp.samp s x), ValB N L B _ y := by
  cases s with
  | bool => intro _ _; trivial
  | base b => cases b <;> intro _ _ <;> trivial
  | index K =>
      intro y hy
      dsimp only [pqAuthChalIface, _root_.ReductionDsl.atomicBaseSamplers,
        _root_.ReductionDsl.unifSamplers, _root_.ReductionDsl.sampleIndex] at hy
      split_ifs at hy with h0
      · rw [mem_support_bind_iff] at hy; rcases hy with ⟨f, -, hf⟩
        rw [mem_support_pure_iff] at hf; subst hf
        exact le_trans (Nat.le_of_lt f.isLt) (le_trans hs hMcN)
      · rw [mem_support_pure_iff] at hy; subst hy; exact Nat.zero_le _

private abbrev AnsB (C : ChallengerOracle) (A : AnsPred (pqAuthChalIface C)) : Prop :=
  ∀ {N L B}, 14563 ≤ B → ∀ g x y, isValidHndlTagB g = true →
    A g x y → ValB N L B ((pqAuthChalIface C).cod g) y

private abbrev SafePost {C : ChallengerOracle} (A : AnsPred (pqAuthChalIface C))
    (w M_c N L B : ℕ) {Γ : PCtx} {t : PTy} (c : HComp C Γ t) (ρ : Env Γ)
    (i : Bool) (uN uL uC : ℕ) : Prop :=
  compFitsW w sEnc A c ρ ∧
  ∀ v ∈ gsupp (pqAuthChalIface C) A (wireEval c ρ),
    ValB (N + uN * stepMul i M_c) (L + uL * stepMul i M_c) (2 ^ uC * B) t v

private theorem compSafeB_branch_step {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {w M_c N L B Nmax Lmax Bmax : ℕ} {i₁ i₂ : Bool} {n₁ n₂ l₁ l₂ c₁ c₂ : ℕ}
    {Γ : PCtx} {t : PTy} {c : HComp C Γ t} {ρ : Env Γ} (isRight : Bool)
    (h1Mc : 1 ≤ M_c)
    (hrc : compSafeB c = (true, if isRight then i₂ else i₁, if isRight then n₂ else n₁,
      if isRight then l₂ else l₁, if isRight then c₂ else c₁))
    (hNle : N + max n₁ n₂ * stepMul (i₁ || i₂) M_c ≤ Nmax)
    (hLle : L + max l₁ l₂ * stepMul (i₁ || i₂) M_c ≤ Lmax)
    (hBle : 2 ^ max c₁ c₂ * B ≤ Bmax)
    (ih : N + (compSafeB c).2.2.1 * stepMul (compSafeB c).2.1 M_c ≤ Nmax →
      L + (compSafeB c).2.2.2.1 * stepMul (compSafeB c).2.1 M_c ≤ Lmax →
      2 ^ (compSafeB c).2.2.2.2 * B ≤ Bmax →
      SafePost A w M_c N L B c ρ (compSafeB c).2.1 (compSafeB c).2.2.1 (compSafeB c).2.2.2.1 (compSafeB c).2.2.2.2) :
    SafePost A w M_c N L B c ρ (i₁ || i₂) (max n₁ n₂) (max l₁ l₂) (max c₁ c₂) := by
  have hStep : ∀ {i₀ n₀ l₀ c₀}, stepMul i₀ M_c ≤ stepMul (i₁ || i₂) M_c →
      n₀ ≤ max n₁ n₂ → l₀ ≤ max l₁ l₂ → c₀ ≤ max c₁ c₂ → compSafeB c = (true, i₀, n₀, l₀, c₀) →
      SafePost A w M_c N L B c ρ (i₁ || i₂) (max n₁ n₂) (max l₁ l₂) (max c₁ c₂) := by
    intro i₀ n₀ l₀ c₀ hi hn hl hc hr
    have hN := Nat.mul_le_mul hn hi; have hL := Nat.mul_le_mul hl hi
    have hB := Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) hc)
    obtain ⟨hf, hv⟩ := ih (by rw [hr]; dsimp only; omega) (by rw [hr]; dsimp only; omega)
      (by rw [hr]; exact le_trans hB hBle)
    rw [hr] at hv; dsimp only at hv
    exact ⟨hf, fun v h => ValB.mono (by omega) (by omega) hB (hv v h)⟩
  cases isRight with
  | false => exact hStep (stepMul_or_le_left i₁ i₂ h1Mc) (le_max_left _ _) (le_max_left _ _) (le_max_left _ _) hrc
  | true => exact hStep (stepMul_or_le_right i₁ i₂ h1Mc) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) hrc

private theorem compSafeB_sound {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {w M_c Nmax Lmax Bmax : ℕ} (ctxMax : FitsCtx w M_c Nmax Lmax Bmax) (hAns : AnsB C A) :
    ∀ {Γ : PCtx} {t : PTy} (c : HComp C Γ t) {N L B : ℕ},
      14563 ≤ B → M_c ≤ N → L + 1 ≤ N → (compSafeB c).1 = true →
      compConstsLe M_c c → compSampLe M_c c →
      N + (compSafeB c).2.2.1 * stepMul (compSafeB c).2.1 M_c ≤ Nmax →
      L + (compSafeB c).2.2.2.1 * stepMul (compSafeB c).2.1 M_c ≤ Lmax →
      2 ^ (compSafeB c).2.2.2.2 * B ≤ Bmax →
      ∀ {ρ : Env Γ}, EnvB N L B ρ →
        SafePost A w M_c N L B c ρ (compSafeB c).2.1 (compSafeB c).2.2.1 (compSafeB c).2.2.2.1 (compSafeB c).2.2.2.2 := by
  have hctx_of : ∀ {N L B k uN uL : ℕ}, 14563 ≤ B → M_c ≤ N → L + 1 ≤ N →
      N + uN ≤ Nmax → L + uL ≤ Lmax → 2 ^ k * B ≤ Bmax → FitsCtx w M_c N L B :=
    fun h14 hM hL hN hLl hB => fitsCtx_mono ctxMax (by omega) hM hL (by omega) (by omega)
      (le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hB)
  have hValFits : ∀ {N' L' B' : ℕ} {t' : PTy} {v : t'.denote},
      N' ≤ Nmax → L' ≤ Lmax → B' ≤ Bmax → ValB N' L' B' t' v → ValFitsW w sEnc t' v :=
    fun hN hL hB hv => valFitsW_of_valB ctxMax.hw64 (fits_of_le (by omega) ctxMax.hN2)
      (fits_of_le (by omega) ctxMax.hL1) (fits_of_le (by omega) ctxMax.hB32) hv
  intro Γ t c
  induction c with
  | ret e =>
      intro N L B h14B hMcN hLN hs hc _ hNle hLle hBle ρ hρ
      have hctx := hctx_of h14B hMcN hLN hNle hLle hBle
      have hRet : ∀ {dA dC dL}, dA ≤ 2 ∧ dC ≤ 5 ∧ dL ≤ 1 →
          exprSafeB false dA dC dL e = true →
          compFitsW w sEnc A (.ret e) ρ ∧
          ∀ v ∈ gsupp (pqAuthChalIface C) A (wireEval (.ret e) ρ),
            ValB (N + dA) (L + dL) (2 ^ dC * B) _ v := fun hd hse =>
        let ⟨hfe, hve⟩ := exprSafeB_sound hctx e false _ _ _ hd hse hc hρ
        ⟨hfe, fun v hv => by rw [mem_gsupp_pure hv]; simpa [exprOutN] using hve⟩
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      by_cases h0 : exprSafeB false 0 0 0 e = true
      · simpa only [SafePost, h0, ↓reduceIte, stepMul, Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul] using
          hRet (by decide) h0
      · by_cases h1 : exprSafeB false 0 1 0 e = true
        · simpa only [SafePost, h0, Bool.false_eq_true, ↓reduceIte, h1, stepMul, Nat.zero_mul, Nat.add_zero, Nat.pow_one] using
            hRet (by decide) h1
        · by_cases h2 : exprSafeB false 1 0 1 e = true
          · simpa only [SafePost, h0, h1, Bool.false_eq_true, ↓reduceIte, h2, stepMul, Nat.one_mul, Nat.pow_zero] using
              hRet (by decide) h2
          · simp [h0, h1, h2] at hs
  | bind c k ihc ihk =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrc : compSafeB c with ⟨oc, ic, nc, lc, cc⟩
      rcases hrk : compSafeB k with ⟨ok, ik, nk, lk, ck⟩
      simp only [hrc, hrk, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      have hm1 := stepMul_or_le_left ic ik ctxMax.h1Mc
      have hm2 := stepMul_or_le_right ic ik ctxMax.h1Mc
      have hN1 : nc * stepMul ic M_c ≤ (nc + nk) * stepMul (ic || ik) M_c :=
        le_trans (Nat.mul_le_mul_left nc hm1) (Nat.mul_le_mul_right _ (Nat.le_add_right nc nk))
      have hL1 : lc * stepMul ic M_c ≤ (lc + lk) * stepMul (ic || ik) M_c :=
        le_trans (Nat.mul_le_mul_left lc hm1) (Nat.mul_le_mul_right _ (Nat.le_add_right lc lk))
      have hB1 : 2 ^ cc * B ≤ Bmax :=
        le_trans (Nat.mul_le_mul_right B (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right cc ck))) hBle
      obtain ⟨hfc, hvc⟩ := ihc h14B hMcN hLN (by rw [hrc]; exact hs.1) hc.1 hsmp.1
        (by rw [hrc]; dsimp only; omega) (by rw [hrc]; dsimp only; omega) (by rw [hrc]; exact hB1) hρ
      rw [hrc] at hvc; dsimp only at hvc
      set N1 := N + nc * stepMul ic M_c; set L1 := L + lc * stepMul ic M_c; set B1 := 2 ^ cc * B
      have h14B1 : 14563 ≤ B1 := le_trans h14B (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _))
      have hLN1 : L1 + 1 ≤ N1 := by
        have hlc := compSafeB_uL_le_uN c; rw [hrc] at hlc; dsimp only at hlc
        have := Nat.mul_le_mul_right (stepMul ic M_c) hlc; dsimp only [N1, L1]; omega
      have hN_sum : nc * stepMul ic M_c + nk * stepMul ik M_c ≤ (nc + nk) * stepMul (ic || ik) M_c := by
        rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left nc hm1) (Nat.mul_le_mul_left nk hm2)
      have hL_sum : lc * stepMul ic M_c + lk * stepMul ik M_c ≤ (lc + lk) * stepMul (ic || ik) M_c := by
        rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul_left lc hm1) (Nat.mul_le_mul_left lk hm2)
      have hBpow : 2 ^ ck * (2 ^ cc * B) = 2 ^ (cc + ck) * B := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ ck), ← Nat.pow_add]
      have hStepK : ∀ x ∈ gsupp (pqAuthChalIface C) A (wireEval c ρ),
          ValFitsW w sEnc _ x ∧ compFitsW w sEnc A k (.cons x ρ) ∧
          ∀ v ∈ gsupp (pqAuthChalIface C) A (wireEval k (.cons x ρ)),
            ValB (N + (nc + nk) * stepMul (ic || ik) M_c)
                 (L + (lc + lk) * stepMul (ic || ik) M_c) (2 ^ (cc + ck) * B) _ v := by
        intro x hx; have hxv := hvc x hx
        have hρ1 : EnvB N1 L1 B1 (.cons x ρ) :=
          EnvB.cons hxv (EnvB.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _)
            (Nat.le_mul_of_pos_left B (Nat.two_pow_pos _)) hρ)
        obtain ⟨hfk, hvk⟩ := ihk h14B1 (le_trans hMcN (Nat.le_add_right _ _)) hLN1
          (by rw [hrk]; exact hs.2) hc.2 hsmp.2
          (by rw [hrk]; dsimp only [N1]; omega) (by rw [hrk]; dsimp only [L1]; omega)
          (by rw [hrk]; dsimp only [B1]; rw [hBpow]; exact hBle) hρ1
        rw [hrk] at hvk; dsimp only at hvk
        exact ⟨hValFits (by omega) (by omega) hB1 hxv, hfk,
          fun v hv => ValB.mono (by omega) (by omega) (le_of_eq hBpow) (hvk v hv)⟩
      exact ⟨⟨hfc, fun x hx => ⟨(hStepK x hx).1, (hStepK x hx).2.1⟩⟩,
        fun v hv => let ⟨x, hx, hv'⟩ := mem_gsupp_bind hv; (hStepK x hx).2.2 v hv'⟩
  | ite b c d ihc ihd =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrc : compSafeB c with ⟨oc, ic, nc, lc, cc⟩; rcases hrd : compSafeB d with ⟨od, id_, nd, ld, cd⟩
      simp only [hrc, hrd, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      obtain ⟨⟨hsb, rfl⟩, rfl⟩ := hs
      have hfb := (exprSafeB_sound (hctx_of h14B hMcN hLN hNle hLle hBle) b false 0 5 0 (by decide) hsb hc.1 hρ).1
      cases hbv : b.eval ρ with
      | false =>
          obtain ⟨hfd, hvd⟩ := compSafeB_branch_step true ctxMax.h1Mc hrd hNle hLle hBle
            (fun h1 h2 h3 => ihd h14B hMcN hLN (by rw [hrd]) hc.2.2 hsmp.2 h1 h2 h3 hρ)
          exact ⟨⟨hfb, by simp [hbv, hfd]⟩, fun v hv => by
            simp only [wireEval, hbv, Bool.false_eq_true, ↓reduceIte] at hv; exact hvd v hv⟩
      | true =>
          obtain ⟨hfc, hvc⟩ := compSafeB_branch_step false ctxMax.h1Mc hrc hNle hLle hBle
            (fun h1 h2 h3 => ihc h14B hMcN hLN (by rw [hrc]) hc.2.1 hsmp.1 h1 h2 h3 hρ)
          exact ⟨⟨hfb, by simp [hbv, hfc]⟩, fun v hv => by
            simp only [wireEval, hbv, ↓reduceIte] at hv; exact hvc v hv⟩
  | caseOpt e n s ihn ihs =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrn : compSafeB n with ⟨on_, in_, nn, ln, cn⟩; rcases hrs : compSafeB s with ⟨os, is_, ns, ls, cs⟩
      simp only [hrn, hrs, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      obtain ⟨⟨hse, rfl⟩, rfl⟩ := hs
      obtain ⟨hfe, hve⟩ := exprSafeB_sound (hctx_of h14B hMcN hLN hNle hLle hBle) e false 0 0 0 (by decide) hse hc.1 hρ
      dsimp only [SafePost, compFitsW, wireEval]
      cases hev : e.eval ρ with
      | none =>
          obtain ⟨hfn, hvn⟩ := compSafeB_branch_step false ctxMax.h1Mc hrn hNle hLle hBle
            (fun h1 h2 h3 => ihn h14B hMcN hLN (by rw [hrn]) hc.2.1 hsmp.1 h1 h2 h3 hρ)
          exact ⟨⟨hfe, hfn⟩, hvn⟩
      | some x =>
          rw [hev] at hve
          obtain ⟨hfs, hvs⟩ := compSafeB_branch_step true ctxMax.h1Mc hrs hNle hLle hBle
            (fun h1 h2 h3 => ihs h14B hMcN hLN (by rw [hrs]) hc.2.2 hsmp.2 h1 h2 h3
              (EnvB.cons (by simpa [ValB, exprOutN] using hve) hρ))
          exact ⟨⟨hfe, hfs⟩, hvs⟩
  | caseSum e l r ihl ihr =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [compSafeB] at hs hNle hLle hBle ⊢
      rcases hrl : compSafeB l with ⟨ol, il, nl, ll, cl⟩; rcases hrr : compSafeB r with ⟨or_, ir, nr, lr, cr⟩
      simp only [hrl, hrr, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      obtain ⟨⟨hse, rfl⟩, rfl⟩ := hs
      obtain ⟨hfe, hve⟩ := exprSafeB_sound (hctx_of h14B hMcN hLN hNle hLle hBle) e false 0 0 0 (by decide) hse hc.1 hρ
      dsimp only [SafePost, compFitsW, wireEval]
      cases hev : e.eval ρ with
      | inl x =>
          rw [hev] at hve
          obtain ⟨hfl, hvl⟩ := compSafeB_branch_step false ctxMax.h1Mc hrl hNle hLle hBle
            (fun h1 h2 h3 => ihl h14B hMcN hLN (by rw [hrl]) hc.2.1 hsmp.1 h1 h2 h3
              (EnvB.cons (by simpa [ValB, exprOutN] using hve) hρ))
          exact ⟨⟨hfe, hfl⟩, hvl⟩
      | inr y =>
          rw [hev] at hve
          obtain ⟨hfr, hvr⟩ := compSafeB_branch_step true ctxMax.h1Mc hrr hNle hLle hBle
            (fun h1 h2 h3 => ihr h14B hMcN hLN (by rw [hrr]) hc.2.2 hsmp.2 h1 h2 h3
              (EnvB.cons (by simpa [ValB, exprOutN] using hve) hρ))
          exact ⟨⟨hfe, hfr⟩, hvr⟩
  | sample s e =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [SafePost, compSafeB, stepMul] at hs hNle hLle hBle ⊢
      simp only [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul] at hNle hLle hBle ⊢
      have hctx := fitsCtx_mono ctxMax (by omega) hMcN hLN hNle hLle hBle
      exact ⟨⟨(exprSafeB_sound hctx e false 0 0 0 (by decide) hs hc hρ).1,
        fun y hy => hValFits hNle hLle hBle (samp_valB hMcN s (e.eval ρ) hsmp y hy)⟩,
        fun v hv => samp_valB hMcN s (e.eval ρ) hsmp v (gsupp_coins_subset A _ hv)⟩
  | query g e =>
      intro N L B h14B hMcN hLN hs hc _ hNle hLle hBle ρ hρ
      dsimp only [SafePost, compSafeB, stepMul] at hs hNle hLle hBle ⊢
      simp only [Nat.zero_mul, Nat.add_zero, Nat.pow_zero, Nat.one_mul, Bool.and_eq_true] at hs hNle hLle hBle ⊢
      have hctx := fitsCtx_mono ctxMax (by omega) hMcN hLN hNle hLle hBle
      exact ⟨⟨(exprSafeB_sound hctx e false 0 5 0 (by decide) hs.2 hc hρ).1,
        fun y hy => hValFits le_rfl le_rfl le_rfl (hAns (le_trans h14B hBle) g (e.eval ρ) y hs.1 hy)⟩,
        fun v hv => hAns h14B g (e.eval ρ) v hs.1 (gsupp_query_inr_subset A g (e.eval ρ) hv)⟩
  | iter n e body ihb =>
      intro N L B h14B hMcN hLN hs hc hsmp hNle hLle hBle ρ hρ
      dsimp only [SafePost, compSafeB, stepMul] at hs hNle hLle hBle ⊢
      rcases hrb : compSafeB body with ⟨ob, ib, nb, lb, cb⟩
      simp only [hrb, ↓reduceIte, Nat.one_mul, Nat.pow_zero, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hs hNle hLle hBle ⊢
      obtain ⟨⟨⟨⟨⟨hse, hsb⟩, rfl⟩, hnb⟩, hlb⟩, rfl⟩ := hs
      have hctx := fitsCtx_mono ctxMax (by omega) hMcN hLN (by omega) (by omega) hBle
      obtain ⟨hfe, hve⟩ := exprSafeB_sound hctx e false 0 0 0 (by decide) hse hc.2.1 hρ
      have hve' : ValB N L B _ (e.eval ρ) := by simpa [exprOutN] using hve
      have hStep := fun (j : ℕ) (hj : j < n) a (haB : ValB (N + j) (L + j) B _ a) =>
        ihb h14B (by omega) (by omega) (by rw [hrb]; exact hsb) hc.2.2 hsmp
          (by rw [hrb]; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]; have := hc.1; omega)
          (by rw [hrb]; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one]; have := hc.1; omega)
          (by rw [hrb]; simpa using hBle)
          (EnvB.cons haB (EnvB.mono (Nat.le_add_right _ _) (Nat.le_add_right _ _) le_rfl hρ))
      have hIter : ∀ j ≤ n,
          ∀ a ∈ gsupp (pqAuthChalIface C) A
            (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)),
            ValB (N + j) (L + j) B _ a := by
        intro j; induction j with
        | zero => intro _ a ha; rw [show a = e.eval ρ by simpa [iterM] using ha]; simpa using hve'
        | succ k ihk =>
            intro hk a ha; rw [iterM_succ_right] at ha
            obtain ⟨a0, ha0, ha1⟩ := mem_gsupp_bind ha
            have hvb := (hStep k (by omega) a0 (ihk (by omega) a0 ha0)).2 a ha1
            rw [hrb] at hvb; simp only [stepMul, Bool.false_eq_true, ↓reduceIte, Nat.mul_one] at hvb
            exact ValB.mono (by omega) (by omega) (by simp) hvb
      exact ⟨⟨fits_of_le (by have := hc.1; omega) ctxMax.hN2, hfe, fun j hj a ha =>
          have haB := hIter j (Nat.le_of_lt hj) a ha
          ⟨hValFits (by have := hc.1; omega) (by have := hc.1; omega) hBle haB, (hStep j hj a haB).1⟩⟩,
        fun v hv => ValB.mono (by have := hc.1; omega) (by have := hc.1; omega) le_rfl (hIter n le_rfl v hv)⟩
  | findM _ _ _ _ | anyM _ _ _ _ | mapM _ _ _ _ | consumeFirstM _ _ _ _ _ | foldM _ _ _ _ _ =>
      intro _ _ _ _ _ _ hs; simp [compSafeB] at hs

/-! ### 1.1. `kernel_rfl` Static `compSafeB` Certificates (Per-Arm) -/

private theorem exprSafeB_rename {Γ Δ : PCtx} {t : PTy} (cmpMode : Bool) (dAdd dCat dCons : ℕ)
    (e : HExpr Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    exprSafeB cmpMode dAdd dCat dCons (exprRename ξ e) = exprSafeB cmpMode dAdd dCat dCons e := by
  induction e generalizing Δ cmpMode dAdd dCat dCons with
  | var _ | unit | bool _ | nat _ | none | nil | appendL _ _ _ | tget _ _ | tset _ _ _ => rfl
  | add _ _ iha ihb => cases cmpMode <;> simp [exprRename, exprSafeB, isNatOne_rename, iha, ihb]
  | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb | pair _ _ iha ihb
  | cons _ _ iha ihb | take _ _ iha ihb | letE _ _ iha ihb | findB _ _ _ iha ihb
  | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb => simp [exprRename, exprSafeB, iha, ihb]
  | mulK _ _ iha | divK _ _ iha | modK _ _ iha | not _ iha | fst _ iha | snd _ iha
  | inl _ iha | inr _ iha | some _ iha | len _ iha | tconst _ iha => simp [exprRename, exprSafeB, iha]
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb => simp [exprRename, exprSafeB, ihc, iha, ihb]
  | op o _ iha => cases o <;> simp [exprRename, exprSafeB, iha]

private theorem compSafeB_rename {C : ChallengerOracle} {Γ Δ : PCtx} {t : PTy}
    (c : HComp C Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    compSafeB (compRename ξ c) = compSafeB c := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => simp [compRename, compSafeB, exprSafeB_rename]
  | bind _ _ ihc ihk | ite _ _ _ ihc ihk | caseOpt _ _ _ ihc ihk | caseSum _ _ _ ihc ihk =>
      simp [compRename, compSafeB, exprSafeB_rename, ihc, ihk]
  | iter _ _ _ ihb => simp [compRename, compSafeB, exprSafeB_rename, ihb]
  | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ => rfl

private def compSafeLe (maxN maxL maxC : ℕ) (r : Bool × Bool × ℕ × ℕ × ℕ) : Prop :=
  r.1 = true ∧ r.2.2.1 ≤ maxN ∧ r.2.2.2.1 ≤ maxL ∧ r.2.2.2.2 ≤ maxC

private def compSafeOk (r : Bool × Bool × ℕ × ℕ × ℕ) : Bool :=
  r.1 && decide (r.2.2.1 ≤ 3) && decide (r.2.2.2.1 ≤ 3) && decide (r.2.2.2.2 ≤ 3)

private theorem compSafeLe_of_bool {r : Bool × Bool × ℕ × ℕ × ℕ} (h : compSafeOk r = true) :
    compSafeLe 3 3 3 r := by
  simp only [compSafeOk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

private theorem compSafeLe_merge {maxN maxL maxC : ℕ} {a b : Bool × Bool × ℕ × ℕ × ℕ}
    (ha : compSafeLe maxN maxL maxC a) (hb : compSafeLe maxN maxL maxC b) :
    compSafeLe maxN maxL maxC (true && a.1 && b.1, a.2.1 || b.2.1, max a.2.2.1 b.2.2.1,
      max a.2.2.2.1 b.2.2.2.1, max a.2.2.2.2 b.2.2.2.2) :=
  ⟨by simp [ha.1, hb.1], Nat.max_le.mpr ⟨ha.2.1, hb.2.1⟩, Nat.max_le.mpr ⟨ha.2.2.1, hb.2.2.1⟩,
    Nat.max_le.mpr ⟨ha.2.2.2, hb.2.2.2⟩⟩

private theorem compSafeLe_dispatchKeyIndQ {C : ChallengerOracle}
    (S : Setup) {Γ : PCtx} {R : PTy} {qE : HExpr Γ (pqKeyIndCodec S).Q} (hqE : exprSafeB false 0 0 0 qE = true)
    {maxN maxL maxC : ℕ} {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14}
    (h1 : compSafeLe maxN maxL maxC (compSafeB a1)) (h2 : compSafeLe maxN maxL maxC (compSafeB a2))
    (h3 : compSafeLe maxN maxL maxC (compSafeB a3)) (h4 : compSafeLe maxN maxL maxC (compSafeB a4))
    (h5 : compSafeLe maxN maxL maxC (compSafeB a5)) (h6 : compSafeLe maxN maxL maxC (compSafeB a6))
    (h7 : compSafeLe maxN maxL maxC (compSafeB a7)) (h8 : compSafeLe maxN maxL maxC (compSafeB a8))
    (h9 : compSafeLe maxN maxL maxC (compSafeB a9)) (h10 : compSafeLe maxN maxL maxC (compSafeB a10))
    (h11 : compSafeLe maxN maxL maxC (compSafeB a11)) (h12 : compSafeLe maxN maxL maxC (compSafeB a12))
    (h13 : compSafeLe maxN maxL maxC (compSafeB a13)) (h14 : compSafeLe maxN maxL maxC (compSafeB a14)) :
    compSafeLe maxN maxL maxC
      (compSafeB (dispatchKeyIndQ (I := pqAuthChalIface C) (R := R) S qE
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14)) := by
  simp only [dispatchKeyIndQ, compSafeB, Expr.v0, exprSafeB, hqE, compSafeB_rename]
  exact compSafeLe_merge h1 (compSafeLe_merge h2 (compSafeLe_merge h3 (compSafeLe_merge h4
    (compSafeLe_merge h5 (compSafeLe_merge h6 (compSafeLe_merge h7 (compSafeLe_merge h8
      (compSafeLe_merge h9 (compSafeLe_merge h10 (compSafeLe_merge h11
        (compSafeLe_merge h12 (compSafeLe_merge h13 h14))))))))))))

private abbrev InitPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : List (Ty pqAtomicSig)}, Var Δ (hndlStateT S) → Var Δ bundleT →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    HComp C Δ (.opt (.prod (PB 1568) (.prod drKeyT (.prod .nat (.list prfCacheEntryT)))))

private abbrev DecPlugT (C : ChallengerOracle) (S : Setup) :=
  ∀ {Δ : List (Ty pqAtomicSig)}, Var Δ (hndlStateT S) → Var Δ spkEntryT → Var Δ hdrT →
    Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (PB 32) → Var Δ (.opt (PB 32)) →
    HComp C Δ (.prod (.opt drKeyT) (.prod .nat (.list prfCacheEntryT)))

private abbrev activeInitOpkC {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (initPlug : InitPlugT C S) :=
  initiateCoreC S b true (fun q => .inl (.pair (.fst q) (.fst (.snd q))))
    (fun q => .fst q) (fun q => .snd (.snd q)) initPlug

private abbrev activeInitNoOpkC {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (initPlug : InitPlugT C S) :=
  initiateCoreC S b false (fun q => .inr (.inl (.pair (.fst q) (.fst (.snd q)))))
    (fun q => .fst q) (fun q => .snd (.snd q)) initPlug

private abbrev activeAcceptOpkC {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (decPlug : DecPlugT C S) :=
  acceptCoreC S b true
    (fun q => .inr (.inr (.inl (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
    (fun q => .snd (.snd (.snd q))) decPlug

private abbrev activeAcceptNoOpkC {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (decPlug : DecPlugT C S) :=
  acceptCoreC S b false
    (fun q => .inr (.inr (.inr (.pair (.fst q) (.pair (.fst (.snd q)) (.fst (.snd (.snd q))))))))
    (fun q => .fst q) (fun q => .fst (.snd q)) (fun q => eFinVal (.fst (.snd (.snd q))))
    (fun q => .snd (.snd (.snd q))) decPlug

private abbrev activeHandleC {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) (initPlug : InitPlugT C S) (decPlug : DecPlugT C S) :
    HComp C [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)) :=
  dispatchKeyIndQ S (.var (.succ .zero))
    (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b useChal) (genOPKArm S b)
    (activeInitOpkC S b initPlug) (activeInitNoOpkC S b initPlug)
    (activeAcceptOpkC S b decPlug) (activeAcceptNoOpkC S b decPlug)
    (testSessionArm S b) (roQueryArm S roMode) (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b) (registerKeyArm S b) (revealSpkSkArm S b)

private abbrev okB {C : ChallengerOracle} {Γ : PCtx} {t : PTy} (c : HComp C Γ t) : Prop :=
  compSafeOk (compSafeB c) = true

local macro "ok_rfl" : tactic => `(tactic| (dsimp only [okB]; as_aux_lemma => kernel_rfl))

private theorem safeB_kemInit (S : Setup) (b : QueryBudget) : okB (hndlKemCcaClampedInitC S b) := by ok_rfl

private theorem safeB_hkdfInit (S : Setup) (b : QueryBudget) : okB (hndlHkdfPrfInitC S b) := by ok_rfl

private theorem safeB_finish {C : ChallengerOracle} (S : Setup) (b : QueryBudget) (hybridCheck : Bool) :
    okB (hndlFinishC (C := C) S b hybridCheck) := by
  cases hybridCheck <;> ok_rfl

private theorem safeB_sharedArms {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) :
    okB (initPrinArm (C := C) S b) ∧ okB (corruptIKArm (C := C) S b) ∧
    okB (genSpkArm (C := C) S b useChal) ∧ okB (genOPKArm (C := C) S b) ∧
    okB (testSessionArm (C := C) S b) ∧ okB (roQueryArm (C := C) S roMode) ∧
    okB (revealDhSecretsArm (C := C) S b allowRevealDh) ∧
    okB (revealSessionKeyArm (C := C) S b) ∧ okB (registerKeyArm (C := C) S b) ∧
    okB (revealSpkSkArm (C := C) S b) :=
  ⟨by ok_rfl, by ok_rfl, by cases useChal <;> ok_rfl, by ok_rfl, by ok_rfl,
   by cases roMode <;> ok_rfl, by cases allowRevealDh <;> ok_rfl, by ok_rfl, by ok_rfl, by ok_rfl⟩

private theorem safeB_kem_core (S : Setup) (b : QueryBudget) :
    okB (activeInitOpkC S b (kemCcaInitPlug S b)) ∧ okB (activeInitNoOpkC S b (kemCcaInitPlug S b)) ∧
    okB (activeAcceptOpkC S b (kemCcaDecPlug S b)) ∧ okB (activeAcceptNoOpkC S b (kemCcaDecPlug S b)) :=
  ⟨by ok_rfl, by ok_rfl, by ok_rfl, by ok_rfl⟩

private theorem safeB_hkdf_core (S : Setup) (b : QueryBudget) :
    okB (activeInitOpkC S b (hkdfPrfInitPlug S b)) ∧ okB (activeInitNoOpkC S b (hkdfPrfInitPlug S b)) ∧
    okB (activeAcceptOpkC S b (hkdfPrfDecPlug S b)) ∧ okB (activeAcceptNoOpkC S b (hkdfPrfDecPlug S b)) :=
  ⟨by ok_rfl, by ok_rfl, by ok_rfl, by ok_rfl⟩

private theorem hndlKemCcaClampedInitC_sampLe (S : Setup) (b : QueryBudget) :
    compSampLe (hndlMaxConst S b) (hndlKemCcaClampedInitC S b) := by
  simp only [hndlKemCcaClampedInitC, letV, bindV, sampBool, sampIndex, compSampLe, sampTagLe,
    hndlMaxConst, activeMSpk, activeMSend, activeMOn]
  exact ⟨trivial, trivial, by omega, by omega, trivial⟩

private theorem hndlHkdfPrfInitC_sampLe (S : Setup) (b : QueryBudget) :
    compSampLe (hndlMaxConst S b) (hndlHkdfPrfInitC S b) := by
  simp only [hndlHkdfPrfInitC, bindV, sampBool, sampIndex, compSampLe, sampTagLe, hndlMaxConst,
    activeMSpk, activeMSend, activeMOn]
  exact ⟨trivial, by omega, by omega, trivial⟩

private theorem hndlFinishC_sampLe {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    compSampLe (hndlMaxConst S b) (hndlFinishC (C := C) S b hybridCheck) :=
  compSampLe_of_noIdx _ _ (by cases hybridCheck <;> (as_aux_lemma => kernel_rfl))

private theorem hndlKemCcaHandleC_sampLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compSampLe (hndlMaxConst S b) (hndlKemCcaHandleC S b roMode allowRevealDh) :=
  compSampLe_of_noIdx _ _ (by cases roMode <;> cases allowRevealDh <;> (as_aux_lemma => kernel_rfl))

private theorem hndlHkdfPrfHandleC_sampLe (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    compSampLe (hndlMaxConst S b) (hndlHkdfPrfHandleC S b roMode allowRevealDh) :=
  compSampLe_of_noIdx _ _ (by cases roMode <;> cases allowRevealDh <;> (as_aux_lemma => kernel_rfl))

private theorem genericHandleC_safeLe {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) {initPlug decPlug}
    (hCore : okB (activeInitOpkC (C := C) S b initPlug) ∧ okB (activeInitNoOpkC (C := C) S b initPlug) ∧
      okB (activeAcceptOpkC (C := C) S b decPlug) ∧ okB (activeAcceptNoOpkC (C := C) S b decPlug)) :
    compSafeLe 3 3 3 (compSafeB (activeHandleC S b useChal roMode allowRevealDh initPlug decPlug)) :=
  let ⟨s0, s1, s2, s3, s8, s13, s11, s9, s12, s10⟩ :=
    safeB_sharedArms (C := C) S b useChal roMode allowRevealDh
  let ⟨c4, c5, c6, c7⟩ := hCore
  compSafeLe_dispatchKeyIndQ S (by rfl)
    (compSafeLe_of_bool s0) (compSafeLe_of_bool s1) (compSafeLe_of_bool s2) (compSafeLe_of_bool s3)
    (compSafeLe_of_bool c4) (compSafeLe_of_bool c5) (compSafeLe_of_bool c6) (compSafeLe_of_bool c7)
    (compSafeLe_of_bool s8) (compSafeLe_of_bool s13) (compSafeLe_of_bool s11) (compSafeLe_of_bool s9)
    (compSafeLe_of_bool s12) (compSafeLe_of_bool s10)

/-! ### 1.2. Arithmetic Headroom (`FitsCtx`), Input `ValB`, & Native-Answer `ValB` -/

private theorem io_1000_le_twice_canon {q_tot nIO B_step : ℕ} (hB : 587776 ≤ B_step) :
    1000 * (nIO + 2 ^ 25) ≤ 2 * (32000 * B_step + 500 * ((q_tot + 1) * (nIO + 1))) := by
  have h1 : 1000 * 2 ^ 25 ≤ 2 * (32000 * B_step) :=
    le_trans (by decide : 1000 * 2 ^ 25 ≤ 2 * (32000 * 587776))
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 32000 hB))
  have h3 : 1000 * nIO ≤ 2 * (500 * ((q_tot + 1) * (nIO + 1))) := by
    have hm := Nat.mul_le_mul_left 1000
      (le_trans (Nat.le_succ nIO) (Nat.le_mul_of_pos_left (nIO + 1) (Nat.succ_pos q_tot)))
    rwa [show 1000 * ((q_tot + 1) * (nIO + 1)) = 2 * (500 * ((q_tot + 1) * (nIO + 1))) by ring] at hm
  have e1 : 1000 * (nIO + 2 ^ 25) = 1000 * 2 ^ 25 + 1000 * nIO := by ring
  have e2 : 2 * (32000 * B_step + 500 * ((q_tot + 1) * (nIO + 1))) =
      2 * (32000 * B_step) + 2 * (500 * ((q_tot + 1) * (nIO + 1))) := by ring
  rw [e1, e2]; exact Nat.add_le_add h1 h3

private theorem ramWidthOK_io_1000 {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    Fits w (1000 * w * (nIO + 2 ^ 25)) := by
  have hT1 : 1000 * (nIO + 2 ^ 25) ≤ 2 * pqCanonTUnif S b nIO :=
    io_1000_le_twice_canon (by have := stepCostBudgetRAM_decomp S b; omega)
  have hT2 : 1000 * (nIO + 2 ^ 25) ≤ 2 * pqCanonTSplit S b q_off nIO :=
    io_1000_le_twice_canon (le_trans (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
      (stepCostBudgetSplitRAM_decomp S b q_off))
  have hRam : ∀ B_step q_tot, 32000 * B_step + 500 * ((q_tot + 1) * (nIO + 1)) ≤ ramTime B_step q_tot nIO :=
    fun _ _ => by
      unfold ramTime ramTime0 ramTimeK ramQueryIOK
      exact le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 32000 ≤ 65536))
        (Nat.mul_le_mul_right _ (by decide : 500 ≤ 1024))) (Nat.le_add_right _ _)
  have hTimeGe : 1000 * (nIO + 2 ^ 25) ≤ 2 * pqxdhRAMTimeMin S b q_off nIO := by
    change 1000 * (nIO + 2 ^ 25) ≤ 2 * min _ _
    rcases Nat.le_total (pqxdhRAMTime S b nIO) (pqxdhRAMTimeSplit S b q_off nIO) with hle | hle
    · rw [min_eq_left hle]; exact le_trans hT1 (Nat.mul_le_mul_left 2 (hRam _ _))
    · rw [min_eq_right hle]; exact le_trans hT2 (Nat.mul_le_mul_left 2 (hRam _ _))
  have hmul' : 1000 * (nIO + 2 ^ 25) * w ≤ (2 * pqxdhRAMTimeMin S b q_off nIO + nIO + 1) * (w + 1) :=
    Nat.mul_le_mul (le_trans hTimeGe (by omega)) (Nat.le_succ w)
  unfold Fits; rw [show 1000 * w * (nIO + 2 ^ 25) = 1000 * (nIO + 2 ^ 25) * w by ring]
  exact lt_of_le_of_lt hmul'
    (lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide) _) (Nat.pow_le_pow_right (by decide) hOK))

private theorem fitsCtx_of_ramWidthOK {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    FitsCtx w (hndlMaxConst S b) (2 * activeMOn S b + 2 ^ 32 + 3 * hndlMaxConst S b)
      (activeMOn S b + 1 + 3 * hndlMaxConst S b) (8 * max 14563 (nIO / 9)) := by
  set M := activeMOn S b; set M_c := hndlMaxConst S b
  set N0 := 2 * M + 2 ^ 32; set L0 := M + 1; set B0 := max 14563 (nIO / 9)
  have hIO1000 := ramWidthOK_io_1000 hOK
  have hsp := canonSpace_lt_two_pow_w_of_ramWidthOK hOK
  have hU : 587776 * (M * (M + 1)) + 587776 ≤ _root_.SignalPqxdh.Security.stepCostBudgetRAM S b := by
    have := stepCostBudgetRAM_decomp S b; have hm : M ≤ b.q_total := Nat.min_le_right _ _
    have := Nat.mul_le_mul hm (Nat.add_le_add_right hm 1); omega
  have hS : 587776 * (M * (M + 1)) + 587776 ≤ _root_.SignalPqxdh.Security.stepCostBudgetSplitRAM S b q_off := by
    have hd := stepCostBudgetSplitRAM_decomp S b q_off; dsimp only at hd
    change 587776 * (min b.q_on b.q_total * (min b.q_on b.q_total + 1)) + 587776 ≤ _; omega
  have hMinQuad : 32000 * (587776 * (M * (M + 1)) + 587776) < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_min
      (le_trans (Nat.mul_le_mul_left 32000 hU) (Nat.le_add_right _ _))
      (le_trans (Nat.mul_le_mul_left 32000 hS) (Nat.le_add_right _ _)))
      (le_trans (Nat.le_add_right _ nIO) (Nat.le_add_right _ 2))) hsp
  have hIO_64k : 64000 * (nIO + 2 ^ 25) < 2 ^ w :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by have := hWin.1; omega)) hIO1000
  have hHalf : 2 * 2 ^ (w - 1) = 2 ^ w := by
    cases w with | zero => have := hWin.1; omega | succ _ => simp [Nat.pow_succ, Nat.mul_comm]
  have hMcGe : 1568 ≤ M_c := Nat.le_max_left _ _
  have hMcLe : M_c ≤ 2 * M + 1568 := by dsimp only [M_c, hndlMaxConst]; omega
  have hQuadMain : M_c * (N0 + 3 * M_c) + 2 * (N0 + 3 * M_c) + 2 < 2 ^ (w - 1) := by
    by_cases hSmall : M ≤ 2 ^ 20
    · have hMcS : M_c ≤ 2 ^ 21 + 1568 := by dsimp only [M_c, hndlMaxConst]; omega
      have hNS : N0 + 3 * M_c ≤ 2 ^ 33 := by dsimp only [N0]; omega
      have := Nat.mul_le_mul hMcS hNS
      have : 2 ^ 63 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by decide) (by have := hWin.1; omega)
      omega
    · have hMcE : M_c = 2 * M := by dsimp only [M_c, hndlMaxConst]; omega
      have hNLe : N0 + 3 * M_c ≤ 4104 * M := by dsimp only [N0]; omega
      have hProd : M_c * (N0 + 3 * M_c) ≤ 8208 * (M * (M + 1)) := by
        calc M_c * (N0 + 3 * M_c) ≤ (2 * M) * (4104 * M) := hMcE ▸ Nat.mul_le_mul_left _ hNLe
          _ = 8208 * (M * M) := by ring
          _ ≤ 8208 * (M * (M + 1)) := Nat.mul_le_mul_left 8208 (Nat.mul_le_mul_left M (Nat.le_succ M))
      have : M ≤ M * (M + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
      omega
  have hB0 : B0 ≤ nIO / 9 + 14563 := by dsimp only [B0]; omega
  have hB32Half : 9 * (32 * (8 * B0)) + 1 < 2 ^ (w - 1) := by omega
  have hNle : N0 + 3 * M_c ≤ M_c * (N0 + 3 * M_c) := Nat.le_mul_of_pos_left _ (by omega)
  refine {
    hw64 := hWin.1, hw192 := hWin.2, h1Mc := by omega, h32B := by dsimp only [B0]; omega,
    hMcN := by dsimp only [N0]; omega, hLN := by dsimp only [N0, L0]; omega,
    hQuad := by unfold Fits; omega, hN2 := by unfold Fits; omega,
    hL1 := by have : L0 + 3 * M_c + 1 ≤ N0 + 3 * M_c := (by dsimp only [N0, L0]; omega); unfold Fits; omega,
    hB32 := by unfold Fits; omega,
    hOpIo := by
      have h16 : opFitsK * (4 * (8 * B0) + 20) ≤ 1000 * (nIO + 2 ^ 25) := by unfold opFitsK; omega
      have hMul : opFitsK * w * (4 * (8 * B0) + 20) ≤ 1000 * w * (nIO + 2 ^ 25) := by
        rw [show opFitsK * w * (4 * (8 * B0) + 20) = w * (opFitsK * (4 * (8 * B0) + 20)) by ring,
            show 1000 * w * (nIO + 2 ^ 25) = w * (1000 * (nIO + 2 ^ 25)) by ring]
        exact Nat.mul_le_mul_left w h16
      exact fits_of_le hMul hIO1000 }

private theorem prim_valB_of_byteBound {N L B : ℕ} (hB : 14563 ≤ B) :
    ∀ {C : ChallengerOracle} (t : PTag)
      (y : ((pqAuthChalIface C).cod (.inl (.inl t))).denote),
      (match t, y with
        | .x25519, bs | .x25519Base, bs | .pow8, bs | .sigPkGen, bs | .sigSign _, bs => bs.length ≤ 14563
        | .kemKeyGen, (pk, sk) => pk.length ≤ 14563 ∧ sk.length ≤ 14563
        | .kemEncaps, none => True
        | .kemEncaps, some (ss, ct) => ss.length ≤ 14563 ∧ ct.length ≤ 14563
        | .kemDecaps, none => True
        | .kemDecaps, some ss => ss.length ≤ 14563
        | .hkdfDerive96 _, (r, c, p) => r.length ≤ 14563 ∧ c.length ≤ 14563 ∧ p.length ≤ 14563
        | _, _ => True) →
      ValB N L B ((pqAuthChalIface C).cod (.inl (.inl t))) y := by
  intro C t y hb
  cases t with
  | x25519 | x25519Base | pow8 | sigPkGen | sigSign _ => exact le_trans hb hB
  | isCanonical | sigVerify _ => trivial
  | kemKeyGen => exact ⟨le_trans hb.1 hB, le_trans hb.2 hB⟩
  | kemEncaps => cases y with | none => trivial | some _ => exact ⟨le_trans hb.1 hB, le_trans hb.2 hB⟩
  | kemDecaps => cases y with | none => trivial | some _ => exact le_trans hb hB
  | hkdfDerive96 _ => exact ⟨le_trans hb.1 hB, le_trans hb.2.1 hB, le_trans hb.2.2 hB⟩

private theorem kemCcaNativeAns_valB {N L B : ℕ} (hB : 14563 ≤ B) :
    ∀ g x y, isValidHndlTagB (C := Wire.kemCcaOracle) g = true →
      hndlKemCcaNativeAns keyIndAnsCap g x y →
      ValB N L B ((pqAuthChalIface Wire.kemCcaOracle).cod g) y := by
  intro g x y hg h
  have hb := kemCcaAnsByteBound_of_native h
  rcases g with (t | _) | ⟨⟩
  · exact prim_valB_of_byteBound hB t y (by cases t with | kemEncaps | kemDecaps => cases y <;> exact hb | _ => exact hb)
  · simp [isValidHndlTagB] at hg
  · cases y with | none => trivial | some _ => exact le_trans hb hB

private theorem hkdfPrfNativeAns_valB {N L B : ℕ} (hB : 14563 ≤ B) :
    ∀ g x y, isValidHndlTagB (C := Wire.hkdfPrfOracle) g = true →
      hndlHkdfPrfNativeAns keyIndAnsCap g x y →
      ValB N L B ((pqAuthChalIface Wire.hkdfPrfOracle).cod g) y := by
  intro g x y hg h
  have hb := hkdfPrfAnsByteBound_of_native h
  rcases g with (t | _) | c
  · exact prim_valB_of_byteBound hB t y (by cases t with | kemEncaps | kemDecaps => cases y <;> exact hb | _ => exact hb)
  · simp [isValidHndlTagB] at hg
  · cases c <;> exact ⟨le_trans hb.1 hB, le_trans hb.2.1 hB, le_trans hb.2.2 hB⟩

private theorem partnerKeys_valB {N L B B0 : ℕ} (hB : B0 ≤ B) {pk : partnerKeysT.denote}
    (h : PartnerKeysLenLe B0 pk) : ValB N L B partnerKeysT pk :=
  ⟨le_trans h.1 hB, le_trans h.2.1 hB, le_trans h.2.2.1 hB,
   by cases hOp : pk.2.2.2.1 with | none => trivial | some x => exact le_trans (h.2.2.2.1 x hOp) hB,
   le_trans h.2.2.2.2.1 hB, le_trans h.2.2.2.2.2.1 hB, le_trans h.2.2.2.2.2.2 hB⟩

private theorem drKey_valB {N L B B0 : ℕ} (hB : B0 ≤ B) {dk : (drKeyT : Ty pqAtomicSig).denote}
    (h : DrKeyLenLe B0 dk) : ValB N L B drKeyT dk :=
  ⟨le_trans h.1 hB, le_trans h.2.1 hB, le_trans h.2.2 hB⟩

private theorem sid_valB {S : Setup} {N L B : ℕ} (hS : SetupFits32 S) (hN : 2 ^ 32 ≤ N)
    (sid : (sidT S).denote) : ValB N L B (sidT S) sid := by
  have hL : ∀ {m k}, m < k → k ≤ 2 ^ 32 → m ≤ N := fun h1 h2 => le_trans (le_of_lt h1) (le_trans h2 hN)
  rcases sid with ⟨u, i⟩ | ⟨u, i⟩ | ⟨k, j, o⟩ | ⟨k, j, l⟩
  · exact ⟨hL u.isLt hS.1, hL i.isLt hS.2.2.2.2.1⟩
  · exact ⟨hL u.isLt hS.1, hL i.isLt hS.2.2.2.2.2⟩
  · exact ⟨hL k.isLt hS.1, hL j.isLt hS.2.1, hL o.isLt hS.2.2.1⟩
  · exact ⟨hL k.isLt hS.1, hL j.isLt hS.2.1, hL l.isLt hS.2.2.2.1⟩

private theorem hndlStateInv_valB {S : Setup} {b : QueryBudget} {maxChal B0 N L B : ℕ}
    (hS : SetupFits32 S) (hOnN : activeMOn S b + 2 ^ 32 ≤ N) (hChalN : maxChal ≤ N)
    (hOnL : activeMOn S b ≤ L) (hB0 : B0 ≤ B) (h32B : 32 ≤ B) (h1568B : kyberPkLen ≤ B)
    {st : (hndlStateT S).denote} (h : HndlStateInv S b maxChal B0 st) :
    ValB N L B (hndlStateT S) st := by
  have hOnN' : activeMOn S b ≤ N := by omega
  have h232N : 2 ^ 32 ≤ N := by omega
  have hMN : ∀ m, min (activeMOn S b) m ≤ N := fun _ => le_trans (Nat.min_le_left _ _) hOnN'
  have hML : ∀ m, min (activeMOn S b) m ≤ L := fun _ => le_trans (Nat.min_le_left _ _) hOnL
  have hRN : ∀ {a k}, a ≤ k → k ≤ 2 ^ 32 → a ≤ N := fun h1 h2 => le_trans h1 (le_trans h2 h232N)
  have lB : ∀ {a}, a ≤ B0 → a ≤ B := fun ha => le_trans ha hB0
  have l32 : ∀ {a}, a = 32 → a ≤ B := fun ha => le_trans (le_of_eq ha) h32B
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩,
    ⟨⟨?_, ?_, ?_⟩,
     ⟨trivial, le_trans h.bStarLe (hMN _), le_trans h.sStarLe (hMN _),
      ⟨le_trans h.chalLen.1 h1568B, le_trans h.chalLen.2.1 h1568B, le_trans h.chalLen.2.2 h32B⟩,
      ⟨le_trans h.onLe hOnN', le_trans h.spkLe (hMN _), le_trans h.sendLe (hMN _),
       le_trans h.recvLe (hMN _), le_trans h.remLe hChalN⟩, ?_⟩⟩⟩
  · exact ⟨le_trans h.prinsLen (hML _), fun e he => let w := h.prinsWf e he
      ⟨hRN w.1 hS.1, l32 w.2.1, lB w.2.2.1, lB w.2.2.2, trivial⟩⟩
  · exact ⟨le_trans h.spksLen (le_trans h.spkLe (hML _)), fun e he => let w := h.spksWf e he
      ⟨⟨hRN w.1 hS.1, hRN w.2.1 hS.2.1⟩,
       ⟨le_trans w.2.2.1 (hMN _), l32 w.2.2.2.1, lB w.2.2.2.2.1, lB w.2.2.2.2.2.1⟩,
       lB w.2.2.2.2.2.2.1, lB w.2.2.2.2.2.2.2.1, trivial, le_trans w.2.2.2.2.2.2.2.2.1 (hML _),
       fun sl hsl => let ws := w.2.2.2.2.2.2.2.2.2 sl hsl
         ⟨le_trans ws.1 (hMN _), lB ws.2.1, lB ws.2.2.1, lB ws.2.2.2⟩⟩⟩
  · exact ⟨le_trans h.opksLen (hML _), fun e he => let w := h.opksWf e he
      ⟨⟨hRN w.1 hS.1, hRN w.2.1 hS.2.1, hRN w.2.2.1 hS.2.2.1⟩,
       l32 w.2.2.2.1, lB w.2.2.2.2.1, lB w.2.2.2.2.2, trivial⟩⟩
  · exact ⟨le_trans h.advLen (le_trans h.onLe hOnL), fun p hp => lB (h.advWf p hp)⟩
  · exact ⟨le_trans h.initLen (le_trans h.sendLe (hML _)), fun s hs => let w := h.initWf s hs
      ⟨⟨sid_valB hS h232N s.1.1, trivial, trivial, trivial, trivial, trivial, trivial⟩,
       partnerKeys_valB hB0 w.1, l32 w.2.1, drKey_valB hB0 w.2.2.1, drKey_valB hB0 w.2.2.2⟩⟩
  · exact ⟨le_trans h.respLen (le_trans h.recvLe (hML _)), fun r hr => let w := h.respWf r hr
      ⟨⟨sid_valB hS h232N r.1.1, trivial, trivial, trivial⟩,
       partnerKeys_valB hB0 w.1, drKey_valB hB0 w.2.1, drKey_valB hB0 w.2.2⟩⟩
  · exact ⟨le_trans h.uOpkLen (le_trans h.recvLe (hML _)), fun k hk => let w := h.uOpkWf k hk
      ⟨hRN w.1 hS.1, hRN w.2.1 hS.2.1, hRN w.2.2 hS.2.2.1⟩⟩
  · exact ⟨le_trans h.uNoOpkLen (le_trans h.recvLe (hML _)), fun k hk => let w := h.uNoOpkWf k hk
      ⟨hRN w.1 hS.1, hRN w.2.1 hS.2.1, hRN w.2.2 hS.2.2.2.1⟩⟩
  · exact ⟨le_trans h.seenLen (le_trans h.recvLe (hML _)), fun t ht => let w := h.seenWf t ht
      ⟨hRN w.1 hS.1, trivial, trivial, le_trans w.2 h32B⟩⟩
  · exact ⟨le_trans h.prfLen (le_trans h.sessSum (le_trans h.onLe hOnL)), fun e he => let w := h.prfWf e he
      ⟨⟨le_trans w.1 (hMN _), le_trans w.2.1 (hMN _)⟩,
       ⟨lB w.2.2.1, lB w.2.2.2.1, lB w.2.2.2.2.1,
        by cases h4 : e.2.1.2.2.2 with | none => trivial | some x => exact lB (w.2.2.2.2.2.1 x h4)⟩,
       drKey_valB hB0 w.2.2.2.2.2.2⟩⟩

private theorem keyIndQ_valB {S : Setup} {N L B Bq : ℕ} (hS : SetupFits32 S) (hN : 2 ^ 32 ≤ N)
    (hB : Bq ≤ B) {q : KeyIndQuery S} (hq : KeyIndQBytesLe Bq q) :
    ValB N L B (keyIndQT S) ((pqKeyIndCodec S).qenc q) := by
  have hL : ∀ {m k}, m < k → k ≤ 2 ^ 32 → m ≤ N := fun h1 h2 => le_trans (le_of_lt h1) (le_trans h2 hN)
  have hBu : ∀ (bu : SignalPqxdh.PreKeyBundleInput),
      (bu.ikB.length ≤ Bq ∧ bu.spkB.length ≤ Bq ∧ bu.spkSig.length ≤ Bq ∧
       bu.pqspkB.length ≤ Bq ∧ bu.pqspkSig.length ≤ Bq ∧
       ∀ p, bu.opkB? = some p → p.2.length ≤ Bq) →
      ValB N L B bundleT (_root_.ReductionDsl.bundleV bu) := fun bu h =>
    ⟨le_trans h.1 hB, trivial, le_trans h.2.1 hB, le_trans h.2.2.1 hB,
     by cases hOp : bu.opkB? with | none => trivial | some p => exact ⟨trivial, le_trans (h.2.2.2.2.2 p hOp) hB⟩,
     trivial, le_trans h.2.2.2.1 hB, le_trans h.2.2.2.2.1 hB⟩
  have hHdr : ∀ (hdr : SignalPqxdh.HandshakeHdr),
      (hdr.ikAPk.length ≤ Bq ∧ hdr.ekAPk.length ≤ Bq ∧ hdr.kemCt.length ≤ Bq) →
      ValB N L B hdrT (_root_.ReductionDsl.hdrV hdr) := fun hdr h =>
    ⟨le_trans h.1 hB, le_trans h.2.1 hB, trivial, by cases hdr.opkId? <;> trivial, trivial, le_trans h.2.2 hB⟩
  cases q with
  | initPrin u | corruptIK u => exact hL u.isLt hS.1
  | genSPK u j | revealSpkSk u j => exact ⟨hL u.isLt hS.1, hL j.isLt hS.2.1⟩
  | genOPK u j o => exact ⟨hL u.isLt hS.1, hL j.isLt hS.2.1, hL o.isLt hS.2.2.1⟩
  | initiateOPK u i bu => exact ⟨hL u.isLt hS.1, hL i.isLt hS.2.2.2.2.1, hBu bu hq⟩
  | initiateNoOPK u i bu => exact ⟨hL u.isLt hS.1, hL i.isLt hS.2.2.2.2.2, hBu bu hq⟩
  | acceptOPK k j o hdr => exact ⟨hL k.isLt hS.1, hL j.isLt hS.2.1, hL o.isLt hS.2.2.1, hHdr hdr hq⟩
  | acceptNoOPK k j l hdr => exact ⟨hL k.isLt hS.1, hL j.isLt hS.2.1, hL l.isLt hS.2.2.2.1, hHdr hdr hq⟩
  | testSession _ | revealSessionKey _ => exact sid_valB hS hN _
  | revealDhSecrets => trivial
  | registerKey _ | roQuery _ => exact le_trans hq hB

/-! ### 1.3. Exported `compFitsW` Theorems (Base & `reSampC`) -/

private theorem compFitsW_of_safeLe {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w) (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    (hAns : AnsB C A) {Γ : PCtx} {t : PTy} (c : HComp C Γ t) {ρ : Env Γ}
    (hSafe : compSafeLe 3 3 3 (compSafeB c))
    (hC : compConstsLe (hndlMaxConst S b) c) (hSmp : compSampLe (hndlMaxConst S b) c)
    (hEnv : EnvB (2 * activeMOn S b + 2 ^ 32) (activeMOn S b + 1) (max 14563 (nIO / 9)) ρ) :
    compFitsW w sEnc A c ρ :=
  let hctx := fitsCtx_of_ramWidthOK (S := S) (b := b) (q_off := q_off) (nIO := nIO) hWin hOK
  (compSafeB_sound hctx hAns c (le_max_left _ _)
    (by dsimp only [hndlMaxConst]; omega) (by omega) hSafe.1 hC hSmp
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.add_le_add_left (Nat.mul_le_mul hSafe.2.2.1 (stepMul_le_mc _ hctx.h1Mc)) _)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hSafe.2.2.2)) hEnv).1

private theorem handleC_compFitsW_of {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {S : Setup} {b : QueryBudget} {maxChal w q_off n nIO : ℕ}
    (hS : SetupFits32 S) (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    (hChal : maxChal ≤ 2 * activeMOn S b + 2 ^ 32) (hAns : AnsB C A)
    (c : HComp C [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)))
    (hSafe : compSafeLe 3 3 3 (compSafeB c))
    (hC : compConstsLe (hndlMaxConst S b) c) (hSmp : compSampLe (hndlMaxConst S b) c)
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) :
    compFitsW w sEnc A c (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) :=
  compFitsW_of_safeLe hWin hOK hAns c hSafe hC hSmp
    (EnvB.cons (hndlStateInv_valB hS (by omega) hChal (Nat.le_succ _) (le_max_left _ _) (by omega)
      (le_trans (by decide : kyberPkLen ≤ 14563) (le_max_left _ _)) hSt)
      (EnvB.cons (keyIndQ_valB hS (by omega) (le_trans (Nat.div_le_div_right hn) (le_max_right _ _))
        (keyIndQ_bytes_le_of_encQ_le hq)) EnvB.nil))

private theorem finishC_compFitsW_of {C : ChallengerOracle} {A : AnsPred (pqAuthChalIface C)}
    {S : Setup} {b : QueryBudget} {maxChal w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S) (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    (hChal : maxChal ≤ 2 * activeMOn S b + 2 ^ 32) (hAns : AnsB C A)
    (hC : compConstsLe (hndlMaxConst S b) (hndlFinishC (C := C) S b hybridCheck))
    {st : (hndlStateT S).denote} (hSt : HndlStateInv S b maxChal 14563 st) (b' : Bool) :
    compFitsW w sEnc A (hndlFinishC (C := C) S b hybridCheck) (.cons st (.cons b' .nil)) :=
  compFitsW_of_safeLe hWin hOK hAns (hndlFinishC (C := C) S b hybridCheck)
    (compSafeLe_of_bool (safeB_finish (C := C) S b hybridCheck)) hC (hndlFinishC_sampLe S b hybridCheck)
    (EnvB.cons (hndlStateInv_valB hS (by omega) hChal (Nat.le_succ _) (le_max_left _ _) (by omega)
      (le_trans (by decide : kyberPkLen ≤ 14563) (le_max_left _ _)) hSt)
      (EnvB.cons (t := .bool) trivial EnvB.nil))

theorem hndlKemCcaClampedInitC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    (x : Bytes × Bytes × Bytes) (hx : (BitCodec.encode x).length ≤ nIO) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap) (hndlKemCcaClampedInitC S b) (.cons x .nil) := by
  have hXLen : x.1.length ≤ nIO / 9 ∧ x.2.1.length ≤ nIO / 9 ∧ x.2.2.length ≤ nIO / 9 := by
    rcases x with ⟨a, c, d⟩
    rw [encode_prod_length, encode_prod_length, bytes_encode_length, bytes_encode_length,
      bytes_encode_length] at hx
    exact ⟨by omega, by omega, by omega⟩
  exact compFitsW_of_safeLe hWin hOK kemCcaNativeAns_valB (hndlKemCcaClampedInitC S b)
    (compSafeLe_of_bool (safeB_kemInit S b))
    (hndlKemCcaClampedRed_constsLe S b false false false).1 (hndlKemCcaClampedInitC_sampLe S b)
    (EnvB.cons ⟨le_trans hXLen.1 (le_max_right _ _), le_trans hXLen.2.1 (le_max_right _ _),
      le_trans hXLen.2.2 (le_max_right _ _)⟩ EnvB.nil)

theorem hndlHkdfPrfInitC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap) (hndlHkdfPrfInitC S b) (.cons () .nil) :=
  compFitsW_of_safeLe hWin hOK hkdfPrfNativeAns_valB (hndlHkdfPrfInitC S b)
    (compSafeLe_of_bool (safeB_hkdfInit S b))
    (hndlHkdfPrfActiveRed_constsLe S b false false false).1 (hndlHkdfPrfInitC_sampLe S b)
    (EnvB.cons (t := .unit) trivial EnvB.nil)

theorem hndlKemCcaHandleC_compFitsW {S : Setup} {b : QueryBudget} {w q_off n nIO : ℕ}
    (roMode allowRevealDh : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (hndlKemCcaHandleC S b roMode allowRevealDh)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) :=
  handleC_compFitsW_of hS hWin hn hOK (by unfold hndlKemDecQueryBudget activeMOn; omega)
    kemCcaNativeAns_valB (hndlKemCcaHandleC S b roMode allowRevealDh)
    (genericHandleC_safeLe S b true roMode allowRevealDh (safeB_kem_core S b))
    (hndlKemCcaClampedRed_constsLe S b roMode allowRevealDh false).2.1
    (hndlKemCcaHandleC_sampLe S b roMode allowRevealDh) hSt q hq

theorem hndlHkdfPrfHandleC_compFitsW {S : Setup} {b : QueryBudget} {w q_off n nIO : ℕ}
    (roMode allowRevealDh : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w) (hn : n ≤ nIO)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st)
    (q : KeyIndQuery S) (hq : ((keyIndGame S).encQ q).length ≤ n) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlHkdfPrfHandleC S b roMode allowRevealDh)
      (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) :=
  handleC_compFitsW_of hS hWin hn hOK (by unfold hndlHkdfPrfQueryBudget activeMOn; omega)
    hkdfPrfNativeAns_valB (hndlHkdfPrfHandleC S b roMode allowRevealDh)
    (genericHandleC_safeLe S b false roMode allowRevealDh (safeB_hkdf_core S b))
    (hndlHkdfPrfActiveRed_constsLe S b roMode allowRevealDh false).2.1
    (hndlHkdfPrfHandleC_sampLe S b roMode allowRevealDh) hSt q hq

theorem hndlKemCcaFinishC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlKemDecQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlKemCcaNativeAns keyIndAnsCap)
      (hndlFinishC (C := Wire.kemCcaOracle) S b hybridCheck) (.cons st (.cons b' .nil)) :=
  finishC_compFitsW_of hybridCheck hS hWin hOK (by unfold hndlKemDecQueryBudget activeMOn; omega)
    kemCcaNativeAns_valB (hndlKemCcaClampedRed_constsLe S b false false hybridCheck).2.2 hSt b'

theorem hndlHkdfPrfFinishC_compFitsW {S : Setup} {b : QueryBudget} {w q_off nIO : ℕ}
    (hybridCheck : Bool) (hS : SetupFits32 S)
    (hWin : RAMWordWindow w)
    (hOK : RAMWidthOK w (2 * pqxdhRAMTimeMin S b q_off nIO) nIO)
    {st : (hndlStateT S).denote}
    (hSt : HndlStateInv S b (hndlHkdfPrfQueryBudget S b) 14563 st) (b' : Bool) :
    compFitsW w sEnc (hndlHkdfPrfNativeAns keyIndAnsCap)
      (hndlFinishC (C := Wire.hkdfPrfOracle) S b hybridCheck) (.cons st (.cons b' .nil)) :=
  finishC_compFitsW_of hybridCheck hS hWin hOK (by unfold hndlHkdfPrfQueryBudget activeMOn; omega)
    hkdfPrfNativeAns_valB (hndlHkdfPrfActiveRed_constsLe S b false false hybridCheck).2.2 hSt b'

end FitsEngine

/-! ## §2. Per-Phase & Per-Kind `GuardedQueriesWithin` -/

section GuardedQueries

private theorem compQFit_true_loc {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (A : AnsPred I) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) (ρ : Env Γ),
      compQFit A (fun _ _ => True) cm ρ := by
  intro Γ t cm
  induction cm with
  | ret _ | sample _ _ | query _ _ => intro _; trivial
  | bind _ _ ihc ihk => intro ρ; exact ⟨ihc ρ, fun x _ => ihk (.cons x ρ)⟩
  | ite b _ _ ihc ihd => intro ρ; dsimp only [compQFit]; cases b.eval ρ <;> simp [ihc ρ, ihd ρ]
  | caseOpt e _ _ ihn ihs => intro ρ; dsimp only [compQFit]; cases e.eval ρ <;> [exact ihn ρ; exact ihs _]
  | caseSum e _ _ ihl ihr => intro ρ; dsimp only [compQFit]; cases e.eval ρ <;> [exact ihl _; exact ihr _]
  | iter _ _ _ ihb => intro ρ _ _ a _; exact ihb (.cons a ρ)
  | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
      intro ρ x _; exact ih (.cons x ρ)
  | foldM _ _ _ _ ih => intro ρ _ _ x _ acc _; exact ih (.cons x (.cons acc ρ))

private theorem comp_queries_rename {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (wt : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ξ : ∀ {a}, Var Γ a → Var Δ a),
      (compRename ξ c).queries wt ws = c.queries wt ws
  | _, _, _, .ret _, _ | _, _, _, .sample _ _, _ | _, _, _, .query _ _, _ => rfl
  | _, _, _, .bind c k, _ | _, _, _, .ite _ c k, _ | _, _, _, .caseOpt _ c k, _ | _, _, _, .caseSum _ c k, _ => by
      simp only [compRename, Comp.queries, comp_queries_rename wt ws c, comp_queries_rename wt ws k]
  | _, _, _, .iter _ _ b, _ | _, _, _, .findM _ _ b, _ | _, _, _, .anyM _ _ b, _
  | _, _, _, .mapM _ _ b, _ | _, _, _, .consumeFirstM _ _ b _, _ | _, _, _, .foldM _ _ _ b, _ => by
      simp only [compRename, Comp.queries, comp_queries_rename wt ws b]

theorem hndlKemCcaClampedInitC_queries_zero (S : Setup) (b : QueryBudget) :
    (hndlKemCcaClampedInitC S b).queries (fun _ => 1) (fun _ => 0) = 0 := rfl

theorem hndlHkdfPrfInitC_queries_zero (S : Setup) (b : QueryBudget) :
    (hndlHkdfPrfInitC S b).queries (fun _ => 1) (fun _ => 0) = 0 := rfl

theorem hndlFinishC_queries_zero {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (hybridCheck : Bool) :
    (hndlFinishC (C := C) S b hybridCheck).queries (fun _ => 1) (fun _ => 0) = 0 := rfl

theorem roQueryArm_queries_le_one {C : ChallengerOracle} (S : Setup) (roMode : Bool) :
    (roQueryArm (C := C) S roMode).queries (fun _ => 1) (fun _ => 0) ≤ 1 := by
  cases roMode with | false => exact Nat.zero_le 1 | true => exact le_rfl

private theorem genericHandleC_queries_le {C : ChallengerOracle} (S : Setup) (b : QueryBudget)
    (useChal roMode allowRevealDh : Bool) {initPlug : InitPlugT C S} {decPlug : DecPlugT C S}
    (hInit : ∀ {Δ} st bu d1 d2 d3 d4?, (initPlug (Δ := Δ) st bu d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) ≤ 2)
    (hDec : ∀ {Δ} st bE hdr d1 d2 d3 d4?, (decPlug (Δ := Δ) st bE hdr d1 d2 d3 d4?).queries (fun _ => 1) (fun _ => 0) ≤ 2) :
    (activeHandleC (C := C) S b useChal roMode allowRevealDh initPlug decPlug).queries
      (fun _ => 1) (fun _ => 0) ≤ activeMSend S b + 12 := by
  have hSpk : (genSpkArm (C := C) S b useChal).queries (fun _ => 1) (fun _ => 0) ≤ activeMSend S b + 5 := by
    cases useChal <;> simp [genSpkArm, guardOnline, bindV, letV, caseOptV, sampBytes32,
      sampRandom64, qPrim, genNormalSlotsC, genChalSlotsC, Comp.queries] <;> omega
  have hI : ∀ isOpk {qT} {mkSid : ∀ {Δ}, HExpr Δ qT → _} {getU getBu},
      (initiateCoreC S b isOpk mkSid getU getBu initPlug).queries (fun _ => 1) (fun _ => 0) ≤ 12 := by
    intro isOpk qT mkSid getU getBu
    simp only [initiateCoreC, guardOnline, letV, bindV, caseOptV, qPrim, sampBytes32, sampDRKey96,
      Comp.queries, Nat.add_zero, Nat.zero_add, max_self, Nat.zero_max, Nat.max_zero, ← Nat.add_assoc]
    exact Nat.add_le_add_left (hInit _ _ _ _ _ _) 10
  have hA : ∀ isOpk {qT} {mkSid : ∀ {Δ}, HExpr Δ qT → _} {getK getJ getOL getHdr},
      (acceptCoreC S b isOpk mkSid getK getJ getOL getHdr decPlug).queries (fun _ => 1) (fun _ => 0) ≤ 8 := by
    intro isOpk qT mkSid getK getJ getOL getHdr
    cases isOpk <;> (
      simp only [acceptCoreC, guardOnline, letV, bindV, caseOptV, qPrim, sampDRKey96, sampBytes32,
        Comp.queries, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.zero_add, max_self,
        Nat.zero_max, Nat.max_zero, ← Nat.add_assoc]
      exact le_trans (Nat.add_le_add_left (hDec _ _ _ _ _ _ _) _) (by decide))
  have hRo := roQueryArm_queries_le_one (C := C) S roMode
  have hDh : (revealDhSecretsArm (C := C) S b allowRevealDh).queries (fun _ => 1) (fun _ => 0) = 0 := by
    cases allowRevealDh <;> rfl
  simp only [activeHandleC, dispatchKeyIndQ, Comp.queries, comp_queries_rename, Nat.max_le]
  have h0 : ∀ n ≤ 12, n ≤ activeMSend S b + 12 := fun _ h => by omega
  exact ⟨h0 2 (by decide), h0 0 (by decide), le_trans hSpk (by omega), h0 2 (by decide),
    le_trans (hI true) (h0 12 le_rfl), le_trans (hI false) (h0 12 le_rfl),
    le_trans (hA true) (h0 8 (by decide)), le_trans (hA false) (h0 8 (by decide)),
    h0 0 (by decide), le_trans hRo (h0 1 (by decide)), le_trans (le_of_eq hDh) (h0 0 (by decide)),
    h0 0 (by decide), h0 2 (by decide), h0 0 (by decide)⟩

theorem hndlKemCcaHandleC_queries_le (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    (hndlKemCcaHandleC S b roMode allowRevealDh).queries (fun _ => 1) (fun _ => 0) ≤
      activeMSend S b + 12 :=
  genericHandleC_queries_le (C := Wire.kemCcaOracle) S b true roMode allowRevealDh
    (initPlug := kemCcaInitPlug S b) (decPlug := kemCcaDecPlug S b)
    (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ => le_rfl)

theorem hndlHkdfPrfHandleC_queries_le (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool) :
    (hndlHkdfPrfHandleC S b roMode allowRevealDh).queries (fun _ => 1) (fun _ => 0) ≤
      activeMSend S b + 12 :=
  genericHandleC_queries_le (C := Wire.hkdfPrfOracle) S b false roMode allowRevealDh
    (initPlug := hkdfPrfInitPlug S b) (decPlug := hkdfPrfDecPlug S b)
    (fun _ _ _ _ _ _ => by
      simp only [hkdfPrfInitPlug, evalSlotKdfPrfC, deriveRealHkdfC, sampDRKey96, sampBytes32,
        letV, bindV, caseOptV, qPrim, Comp.queries]; omega)
    (fun _ _ _ _ _ _ _ => by
      simp only [hkdfPrfDecPlug, evalSlotKdfPrfC, deriveRealHkdfC, sampDRKey96, sampBytes32,
        letV, bindV, caseOptV, qPrim, Comp.queries]; omega)

theorem activeMSend_add_12_le_pqCanonQKind0 (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    activeMSend S b + 12 ≤ pqCanonQKind S b q_off 0 := by
  dsimp only [pqCanonQKind, Matrix.cons_val_zero, activeMSend, activeMOn]
  have : min (min b.q_on b.q_total) S.N_send_tot ≤ min (min b.q_on b.q_total) S.N_sess_tot :=
    le_min (Nat.min_le_left _ _)
      (le_trans (Nat.min_le_right _ _) (by unfold _root_.SignalPqxdh.Setup.N_sess_tot; omega))
  omega

theorem one_le_pqCanonQKind1 (S : Setup) (b : QueryBudget) (q_off : ℕ) :
    1 ≤ pqCanonQKind S b q_off 1 := by
  unfold pqCanonQKind; change 1 ≤ 16 * min b.q_on b.q_total + 2500; omega

/-- Generic `GuardedQueriesWithin` for any `reSampC f cm` at `Q_cap ≥ cm.queries 1 0`. -/
theorem reSampC_guardedQueriesWithin_of_le {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (A : AnsPred I) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cm : Comp pqAtomicOps I Γ t) (ρ : Env Γ) {Q_cap : ℕ}
    (hQ : cm.queries (fun _ => 1) (fun _ => 0) ≤ Q_cap) :
    GuardedQueriesWithin (reSampI I f) (fun g x y => A g x y) (fun _ _ => True) (fun _ => 1) Q_cap
      (wireEval (reSampC f cm) ρ) :=
  (wireEval_queriesWithin (I := reSampI I f) (fun g x y => A g x y) (fun _ _ => True)
    (fun _ => 1) (fun _ => 0) (reSampC f cm) ρ (compQFit_true_loc _ _ ρ)).mono
    (le_trans (le_of_eq (queries_reSampC f (fun _ => 1) (fun _ => 0) cm)) hQ)

private theorem reSampC_rename {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps I Γ t)
    (ξ : ∀ {a}, Var Γ a → Var Δ a) :
    reSampC f (compRename ξ c) = compRename ξ (reSampC f c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [compRename, reSampC, ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => simp only [compRename, reSampC, ih]

private theorem wireEval_reSampC_wk1 {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) {A B : Ty pqAtomicSig} {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps I (A :: Γ) t) (a : A.denote) (b : B.denote) (ρ : Env Γ) :
    wireEval (reSampC f (compRename (fun {_} => wkRen1) c)) (.cons a (.cons b ρ)) =
      wireEval (reSampC f c) (.cons a ρ) := by
  rw [reSampC_rename]
  exact wireEval_rename (reSampC f c) (fun {_} => wkRen1) (.cons a ρ) (.cons a (.cons b ρ))
    (fun v => by cases v <;> rfl)

private theorem wireEval_reSampC_dispatch_ro {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (f : SampFn I) (S : Setup) {σ R : Ty pqAtomicSig}
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14} (st : σ.denote) (sec : Bytes) :
    wireEval
      (reSampC f (dispatchKeyIndQ (I := I) (R := R) S (.var (.succ .zero))
        a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14))
      (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil)) =
    wireEval (reSampC f a10)
      (.cons sec (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) := by
  simp only [dispatchKeyIndQ, reSampC, wireEval, Expr.eval, Expr.v0, Env.get, pqKeyIndCodec,
    keyIndQenc, wireEval_reSampC_wk1]

/-- Kind-1 (`.roQuery`) `GuardedQueriesWithin` at `Q_cap = 1 ≤ pqCanonQKind S b q_off 1` for
`reSampC f (hndlKemCcaHandleC ...)` and `reSampC f (hndlHkdfPrfHandleC ...)`. -/
theorem reSampC_kemCcaHandle_ro_guarded (f : SampFn pqKemCcaIface) (A : AnsPred pqKemCcaIface)
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    (st : (hndlStateT S).denote) (sec : Bytes) :
    GuardedQueriesWithin (reSampI pqKemCcaIface f) (fun g x y => A g x y) (fun _ _ => True)
      (fun _ => 1) 1
      (wireEval (reSampC f (hndlKemCcaHandleC S b roMode allowRevealDh))
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
  (wireEval_reSampC_dispatch_ro f S st sec) ▸
    reSampC_guardedQueriesWithin_of_le f A (roQueryArm S roMode) _ (roQueryArm_queries_le_one S roMode)

theorem reSampC_hkdfPrfHandle_ro_guarded (f : SampFn pqHkdfPrfIface) (A : AnsPred pqHkdfPrfIface)
    (S : Setup) (b : QueryBudget) (roMode allowRevealDh : Bool)
    (st : (hndlStateT S).denote) (sec : Bytes) :
    GuardedQueriesWithin (reSampI pqHkdfPrfIface f) (fun g x y => A g x y) (fun _ _ => True)
      (fun _ => 1) 1
      (wireEval (reSampC f (hndlHkdfPrfHandleC S b roMode allowRevealDh))
        (.cons st (.cons ((pqKeyIndCodec S).qenc (.roQuery sec)) .nil))) :=
  (wireEval_reSampC_dispatch_ro f S st sec) ▸
    reSampC_guardedQueriesWithin_of_le f A (roQueryArm S roMode) _ (roQueryArm_queries_le_one S roMode)

end GuardedQueries

/-! ## §3. Exact `IsQueryBoundP` Bounds on `R.eval` (`q_prim`, `q_dec`, `q_prf`) -/

section ExactQueryBounds

private theorem isQueryBoundP_query_zero_loc {ι : Type} (spec : OracleSpec ι)
    (P : ι → Prop) [DecidablePred P] (q : ι) (hq : ¬ P q) :
    IsQueryBoundP (query (spec := spec) q : OracleComp spec (spec.Range q)) P 0 := by
  change IsQueryBoundP ((liftM (spec.query q) : OracleComp spec (spec.Range q)) >>= pure) P 0
  rw [isQueryBoundP_query_bind_iff]; exact ⟨Or.inl hq, fun _ => by simp⟩

private theorem eval_qPrim_bound_of {C : ChallengerOracle} {In : Ty pqAtomicSig}
    (S : Setup) (b : QueryBudget)
    (R : CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S)
      In .unit .bool .bool)
    (hInit0 : R.init.queries (fun _ => 1) (fun _ => 0) = 0)
    (hFin0 : R.finish.queries (fun _ => 1) (fun _ => 0) = 0)
    (hHandle : R.handle.queries (fun _ => 1) (fun _ => 0) ≤ activeMSend S b + 12)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : (A ()).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total) (x : In.denote) :
    (R.eval A x).IsQueryBoundP (fun q => isPrimQuery q = true) (primQueryBudget S b) := by
  have hQ := CostedReduction.queryBound_eval R (fun q => isPrimQuery q = true) (fun _ => 1) (fun _ => 0)
    (fun _ _ _ => le_rfl)
    (fun n => isQueryBoundP_query_zero_loc (SignalPqxdh.PrimBaseSpec + C.spec)
      (fun q => isPrimQuery q = true) (.inl (.inl n)) (by simp [isPrimQuery]))
    A b.q_total (fun _ => hA) x
  refine hQ.mono ?_
  dsimp only [CostedReduction.totalQueries]; rw [hInit0, hFin0, Nat.zero_add, Nat.add_zero]
  have hSend : activeMSend S b ≤ S.N_sess_tot := by
    unfold activeMSend _root_.SignalPqxdh.Setup.N_sess_tot; omega
  have hMul : b.q_total * (activeMSend S b + 12) ≤ (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) :=
    Nat.mul_le_mul (Nat.le_succ _) (by omega)
  have h16 : (b.q_total + 1) * (5 * S.N_dh + S.N_sess_tot + 12) ≤ primQueryBudget S b := by
    unfold primQueryBudget; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ (by decide)
  exact le_trans (Nat.mul_le_mul_left b.q_total hHandle) (le_trans hMul h16)

theorem hndlKemCcaClampedRed_eval_qPrim_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : (A ()).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total)
    (x : Bytes × Bytes × Bytes) :
    ((hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval A x).IsQueryBoundP
      (fun q => isPrimQuery q = true) (primQueryBudget S b) :=
  eval_qPrim_bound_of (C := Wire.kemCcaOracle) S b
    (hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck)
    (hndlKemCcaClampedInitC_queries_zero S b) (hndlFinishC_queries_zero (C := Wire.kemCcaOracle) S b hybridCheck)
    (hndlKemCcaHandleC_queries_le S b roMode allowRevealDh) A hA x

theorem hndlHkdfPrfActiveRed_eval_qPrim_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hA : (A ()).IsQueryBoundP (isGameQuery (G := keyIndSpec S)) b.q_total) :
    ((hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval A ()).IsQueryBoundP
      (fun q => isPrimQuery q = true) (primQueryBudget S b) :=
  eval_qPrim_bound_of (C := Wire.hkdfPrfOracle) S b
    (hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck)
    (hndlHkdfPrfInitC_queries_zero S b) (hndlFinishC_queries_zero (C := Wire.hkdfPrfOracle) S b hybridCheck)
    (hndlHkdfPrfHandleC_queries_le S b roMode allowRevealDh) A hA ()

/-! ### 3.1. Unconditional `vRemChal` Potential Bounds (`q_dec` & `q_prf`) -/

private abbrev RComp (C : ChallengerOracle) := OracleComp (SignalPqxdh.PrimBaseSpec + C.spec)
private abbrev QB {C : ChallengerOracle} {α : Type} (m : RComp C α) (n : ℕ) : Prop :=
  m.IsQueryBoundP (fun q => q.isRight = true) n

private def isRightW {C : ChallengerOracle} : (pqAuthChalIface C).Tag → ℕ
  | .inl _ => 0
  | .inr _ => 1

private theorem bind_zero_right_pot {C : ChallengerOracle} {α β : Type}
    {oa : RComp C α} {k : α → RComp C β} {m : ℕ}
    (hoa : QB oa 0) (hk : ∀ a ∈ support oa, QB (k a) m) : QB (oa >>= k) m := by
  simpa using isQueryBoundP_bind hoa hk

private theorem comp_right_zero {C : ChallengerOracle} {Γ : PCtx} {t : PTy}
    (c : HComp C Γ t) (h0 : c.queries isRightW (fun _ => 0) = 0) (ρ : Env Γ) : QB (c.eval ρ) 0 := by
  have h := Comp.queryBound_eval (I := pqAuthChalIface C) (fun q => q.isRight = true)
    isRightW (fun _ => 0) (fun g _ hg => by cases g <;> simp [isRightW] at hg ⊢)
    (fun n => isQueryBoundP_query_zero_loc (SignalPqxdh.PrimBaseSpec + C.spec)
      (fun q => q.isRight = true) (.inl (.inl n)) (by simp)) c ρ
  rwa [h0] at h

-- Head-only CPS `QB` combinators (zero `Comp.eval` unfolding)
private theorem ret_rem_pot {C : ChallengerOracle} {Γ : PCtx} {τ : PTy} {β : Type}
    {e : HExpr Γ τ} {ρ : Env Γ} {k : τ.denote → RComp C β} {m : ℕ}
    (h : QB (k (e.eval ρ)) m) : QB ((Comp.ret (I := pqAuthChalIface C) e).eval ρ >>= k) m := by
  simpa [Comp.eval] using h

private theorem letV_rem_pot_eq {C : ChallengerOracle} {Γ : PCtx} {τ₁ τ₂ : PTy} {β : Type}
    {e : HExpr Γ τ₁} {f : Var (τ₁ :: Γ) τ₁ → HComp C (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → RComp C β} {m : ℕ}
    (h : ∀ x, x = e.eval ρ → QB ((f .zero).eval (.cons x ρ) >>= k) m) :
    QB ((letV e f).eval ρ >>= k) m := by
  dsimp only [letV, Comp.eval]; simpa [pure_bind] using h (e.eval ρ) rfl

private theorem letV_rem_pot {C : ChallengerOracle} {Γ : PCtx} {τ₁ τ₂ : PTy} {β : Type}
    {e : HExpr Γ τ₁} {f : Var (τ₁ :: Γ) τ₁ → HComp C (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → RComp C β} {m : ℕ}
    (h : ∀ x, QB ((f .zero).eval (.cons x ρ) >>= k) m) : QB ((letV e f).eval ρ >>= k) m :=
  letV_rem_pot_eq fun x _ => h x

private theorem bindV_rem_pot {C : ChallengerOracle} {Γ : PCtx} {τ₁ τ₂ : PTy} {β : Type}
    {c : HComp C Γ τ₁} {f : Var (τ₁ :: Γ) τ₁ → HComp C (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → RComp C β} {m : ℕ}
    (h : QB (c.eval ρ >>= fun x => (f .zero).eval (.cons x ρ) >>= k) m) :
    QB ((bindV c f).eval ρ >>= k) m := by
  dsimp only [bindV, Comp.eval]; rwa [bind_assoc]

private theorem bindZ {C : ChallengerOracle} {Γ : PCtx} {τ₁ τ₂ : PTy} {β : Type}
    {c : HComp C Γ τ₁} {f : Var (τ₁ :: Γ) τ₁ → HComp C (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → RComp C β} {m : ℕ}
    (h : ∀ x, QB ((f .zero).eval (.cons x ρ) >>= k) m)
    (h0 : c.queries isRightW (fun _ => 0) = 0 := by rfl) : QB ((bindV c f).eval ρ >>= k) m :=
  bindV_rem_pot (bind_zero_right_pot (comp_right_zero c h0 ρ) fun x _ => h x)

private theorem ite_rem_pot {C : ChallengerOracle} {Γ : PCtx} {τ : PTy} {β : Type}
    {b : HExpr Γ .bool} {c d : HComp C Γ τ} {ρ : Env Γ} {k : τ.denote → RComp C β} {m : ℕ}
    (ht : b.eval ρ = true → QB (c.eval ρ >>= k) m)
    (hf : b.eval ρ = false → QB (d.eval ρ >>= k) m) :
    QB ((Comp.ite b c d).eval ρ >>= k) m := by
  dsimp only [Comp.eval]; cases hb : b.eval ρ <;> [simpa using hf hb; simpa using ht hb]

private theorem caseOptV_rem_pot {C : ChallengerOracle} {Γ : PCtx} {τ₁ τ₂ : PTy} {β : Type}
    {o : HExpr Γ (.opt τ₁)} {kn : HComp C Γ τ₂} {ks : Var (τ₁ :: Γ) τ₁ → HComp C (τ₁ :: Γ) τ₂}
    {ρ : Env Γ} {k : τ₂.denote → RComp C β} {m : ℕ}
    (hn : o.eval ρ = none → QB (kn.eval ρ >>= k) m)
    (hs : ∀ x, o.eval ρ = some x → QB ((ks .zero).eval (.cons x ρ) >>= k) m) :
    QB ((caseOptV o kn ks).eval ρ >>= k) m := by
  dsimp only [caseOptV, Comp.eval]; cases ho : o.eval ρ <;> [exact hn ho; exact hs _ ho]

private theorem guardOnline_rem_pot {C : ChallengerOracle} {S : Setup} {b : QueryBudget} {qT : PTy}
    {body : Var [qT, hndlStateT S, keyIndQT S] qT → Var [qT, hndlStateT S, keyIndQT S] (hndlStateT S) →
      HComp C [qT, hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S))}
    {q : qT.denote} {st : St S} {qRaw : (keyIndQT S).denote} {β : Type}
    {k : CResp S → RComp C β} (hk : ∀ v, QB (k v) (vRemChal v.2))
    (hBody : QB ((body .zero (.succ .zero)).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k) (vRemChal st)) :
    QB ((guardOnline S b body).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k) (vRemChal st) :=
  ite_rem_pot (fun _ => hBody) (fun _ => ret_rem_pot (hk _))

private def varEq : {Γ : PCtx} → {a b : PTy} → Var Γ a → Var Γ b → Bool
  | _ :: _, _, _, .zero, .zero => true
  | _ :: _, _, _, .succ v, .succ w => varEq v w
  | _, _, _, _, _ => false

private theorem var_heq_of_varEq :
    ∀ {Γ : PCtx} {a b : PTy} (v : Var Γ a) (w : Var Γ b), varEq v w = true → a = b ∧ HEq v w
  | _ :: _, _, _, .zero, .zero, _ => ⟨rfl, HEq.rfl⟩
  | _ :: _, _, _, .succ v, .succ w, h => by
      obtain ⟨rfl, h'⟩ := var_heq_of_varEq v w h; exact ⟨rfl, by cases h'; rfl⟩

private def exprIsVar {Γ : PCtx} {u : PTy} (w : Var Γ u) : {t : PTy} → HExpr Γ t → Bool
  | _, .var v => varEq v w | _, _ => false

private theorem exprIsVar_sound {Γ : PCtx} {u t : PTy} (w : Var Γ u) (e : HExpr Γ t)
    (h : exprIsVar w e = true) (ρ : Env Γ) : ∃ (ht : t = u), (ht ▸ e).eval ρ = ρ.get w := by
  cases e with
  | var v => obtain ⟨rfl, hV⟩ := var_heq_of_varEq v w h; cases hV; exact ⟨rfl, rfl⟩
  | _ => simp [exprIsVar] at h

private def exprUnFst {Γ : PCtx} : {t : PTy} → HExpr Γ t → Option (Σ u, HExpr Γ u)
  | _, .fst e => some ⟨_, e⟩ | _, _ => none

private def exprUnSnd {Γ : PCtx} : {t : PTy} → HExpr Γ t → Option (Σ u, HExpr Γ u)
  | _, .snd e => some ⟨_, e⟩ | _, _ => none

private theorem exprUnFst_sound {Γ : PCtx} {t : PTy} (e : HExpr Γ t) {u : PTy} {x : HExpr Γ u}
    (h : exprUnFst e = some ⟨u, x⟩) (ρ : Env Γ) :
    ∃ b, ∃ hu : u = .prod t b, e.eval ρ = ((hu ▸ x).eval ρ).1 := by
  cases e with
  | fst y => dsimp only [exprUnFst] at h; injection h with h; cases h; exact ⟨_, rfl, rfl⟩
  | _ => simp [exprUnFst] at h

private theorem exprUnSnd_sound {Γ : PCtx} {t : PTy} (e : HExpr Γ t) {u : PTy} {x : HExpr Γ u}
    (h : exprUnSnd e = some ⟨u, x⟩) (ρ : Env Γ) :
    ∃ a, ∃ hu : u = .prod a t, e.eval ρ = ((hu ▸ x).eval ρ).2 := by
  cases e with
  | snd y => dsimp only [exprUnSnd] at h; injection h with h; cases h; exact ⟨_, rfl, rfl⟩
  | _ => simp [exprUnSnd] at h

private def exprPair1 {Γ : PCtx} : {t : PTy} → HExpr Γ t → Option (Σ u, HExpr Γ u)
  | _, .pair a _ => some ⟨_, a⟩ | _, _ => none

private def exprPair2 {Γ : PCtx} : {t : PTy} → HExpr Γ t → Option (Σ u, HExpr Γ u)
  | _, .pair _ b => some ⟨_, b⟩ | _, _ => none

private theorem exprPair1_sound {Γ : PCtx} {t a b : PTy} (e : HExpr Γ t) (ht : t = .prod a b)
    {u : PTy} {x : HExpr Γ u} (h : exprPair1 e = some ⟨u, x⟩) (ρ : Env Γ) :
    ∃ (hu : u = a), (hu ▸ x).eval ρ = ((ht ▸ e).eval ρ).1 := by
  cases e with
  | pair _ _ => dsimp only [exprPair1] at h; injection h with h; cases h; cases ht; exact ⟨rfl, rfl⟩
  | _ => simp [exprPair1] at h

private theorem exprPair2_sound {Γ : PCtx} {t a b : PTy} (e : HExpr Γ t) (ht : t = .prod a b)
    {u : PTy} {x : HExpr Γ u} (h : exprPair2 e = some ⟨u, x⟩) (ρ : Env Γ) :
    ∃ (hu : u = b), (hu ▸ x).eval ρ = ((ht ▸ e).eval ρ).2 := by
  cases e with
  | pair _ _ => dsimp only [exprPair2] at h; injection h with h; cases h; cases ht; exact ⟨rfl, rfl⟩
  | _ => simp [exprPair2] at h

private def exprUnSnd4 {Γ : PCtx} {t : PTy} (e : HExpr Γ t) : Option (Σ u, HExpr Γ u) :=
  (exprUnSnd e).bind fun ⟨_, e1⟩ => (exprUnSnd e1).bind fun ⟨_, e2⟩ =>
  (exprUnSnd e2).bind fun ⟨_, e3⟩ => exprUnSnd e3

private theorem exprUnSnd4_sound {Γ : PCtx} {t u : PTy} (e : HExpr Γ t) {x : HExpr Γ u}
    (h : exprUnSnd4 e = some ⟨u, x⟩) (ρ : Env Γ) :
    ∃ a b c d, ∃ hu : u = .prod a (.prod b (.prod c (.prod d t))), e.eval ρ = ((hu ▸ x).eval ρ).2.2.2.2 := by
  simp only [exprUnSnd4, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, e1⟩, h1, ⟨_, e2⟩, h2, ⟨_, e3⟩, h3, h4⟩ := h
  obtain ⟨a1, rfl, p1⟩ := exprUnSnd_sound e h1 ρ
  obtain ⟨a2, rfl, p2⟩ := exprUnSnd_sound e1 h2 ρ
  obtain ⟨a3, rfl, p3⟩ := exprUnSnd_sound e2 h3 ρ
  obtain ⟨a4, rfl, p4⟩ := exprUnSnd_sound e3 h4 ρ
  exact ⟨a4, a3, a2, a1, rfl, by rw [p1, p2, p3, p4]⟩

private def exprPair2_4 {Γ : PCtx} {t : PTy} (e : HExpr Γ t) : Option (Σ u, HExpr Γ u) :=
  (exprPair2 e).bind fun ⟨_, e1⟩ => (exprPair2 e1).bind fun ⟨_, e2⟩ =>
  (exprPair2 e2).bind fun ⟨_, e3⟩ => exprPair2 e3

private theorem exprPair2_4_sound {Γ : PCtx} {t a b c d r : PTy} (e : HExpr Γ t)
    (ht : t = .prod a (.prod b (.prod c (.prod d r)))) {u : PTy} {x : HExpr Γ u}
    (h : exprPair2_4 e = some ⟨u, x⟩) (ρ : Env Γ) :
    ∃ (hu : u = r), (hu ▸ x).eval ρ = ((ht ▸ e).eval ρ).2.2.2.2 := by
  simp only [exprPair2_4, Option.bind_eq_some_iff] at h
  obtain ⟨⟨_, e1⟩, h1, ⟨_, e2⟩, h2, ⟨_, e3⟩, h3, h4⟩ := h
  obtain ⟨rfl, p1⟩ := exprPair2_sound e ht h1 ρ
  obtain ⟨rfl, p2⟩ := exprPair2_sound e1 rfl h2 ρ
  obtain ⟨rfl, p3⟩ := exprPair2_sound e2 rfl h3 ρ
  obtain ⟨rfl, p4⟩ := exprPair2_sound e3 rfl h4 ρ
  exact ⟨rfl, by rw [p4, p3, p2, p1]⟩

private theorem option_bind_elim_true {α β : Type} {o : Option α} {f : α → Option β} {p : β → Bool}
    (h : (o.bind f).elim false p = true) : ∃ a b, o = some a ∧ f a = some b ∧ p b = true := by
  cases ho : o with
  | none => simp [ho] at h
  | some a =>
      cases hf : f a with
      | none => simp [ho, hf] at h
      | some b => exact ⟨a, b, rfl, hf, by simpa [ho, hf] using h⟩

private def exprIsCtrlOf {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S)) {t : PTy} (e : HExpr Γ t) : Bool :=
  ((exprUnSnd e).bind fun ⟨_, e1⟩ => exprUnSnd e1).elim false fun ⟨_, x⟩ => exprIsVar stv x

private theorem exprIsCtrlOf_sound {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S))
    {t : PTy} (e : HExpr Γ t) (ρ : Env Γ) (h : exprIsCtrlOf stv e = true) :
    ∃ (ht : t = ctrlGroupT), (ht ▸ e).eval ρ = (ρ.get stv).2.2 := by
  obtain ⟨⟨_, e1⟩, ⟨_, x⟩, h1, h2, hx⟩ := option_bind_elim_true h
  obtain ⟨_, rfl, p1⟩ := exprUnSnd_sound e h1 ρ
  obtain ⟨_, rfl, p2⟩ := exprUnSnd_sound e1 h2 ρ
  obtain ⟨hTy, hx'⟩ := exprIsVar_sound stv x hx ρ
  dsimp only [hndlStateT] at hTy; cases hTy; exact ⟨rfl, by rw [p1, p2, hx']⟩

private def exprIsRemOf {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S)) {t : PTy} (e : HExpr Γ t) : Bool :=
  ((exprUnSnd4 e).bind fun ⟨_, e1⟩ => (exprUnFst e1).bind fun ⟨_, e2⟩ => exprUnSnd4 e2).elim false
    fun ⟨_, c⟩ => exprIsCtrlOf stv c

private theorem exprIsRemOf_sound {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S))
    {t : PTy} (e : HExpr Γ t) (ht : t = .nat) (ρ : Env Γ) (h : exprIsRemOf stv e = true) :
    (ht ▸ e).eval ρ = vRemChal (ρ.get stv) := by
  subst ht
  obtain ⟨⟨_, e1⟩, ⟨_, c⟩, h1, h23, hc⟩ := option_bind_elim_true h
  obtain ⟨⟨_, e2⟩, h2, h3⟩ := Option.bind_eq_some_iff.mp h23
  obtain ⟨_, _, _, _, rfl, p1⟩ := exprUnSnd4_sound e h1 ρ
  obtain ⟨_, rfl, p2⟩ := exprUnFst_sound e1 h2 ρ
  obtain ⟨_, _, _, _, rfl, p3⟩ := exprUnSnd4_sound e2 h3 ρ
  obtain ⟨hTy, hEq⟩ := exprIsCtrlOf_sound stv c ρ hc
  dsimp only [ctrlGroupT, ctrsT] at hTy
  cases hTy; rw [p1, p2, p3, hEq]; rfl

private def exprIsCtrs0 {Γ : PCtx} {u : PTy} {t : PTy} (e : HExpr (u :: Γ) t) : Bool :=
  ((exprUnFst e).bind fun ⟨_, e1⟩ => exprUnSnd4 e1).elim false fun ⟨_, x⟩ => exprIsVar .zero x

private theorem exprIsCtrs0_sound {Γ : PCtx} {t : PTy} (e : HExpr (ctrlGroupT :: Γ) t)
    (h : exprIsCtrs0 e = true) (v : ctrlGroupT.denote) (ρ : Env Γ) :
    ∃ (ht : t = ctrsT), (ht ▸ e).eval (.cons v ρ) = v.2.2.2.2.1 := by
  obtain ⟨⟨_, e1⟩, ⟨_, x⟩, h1, h2, hx⟩ := option_bind_elim_true h
  obtain ⟨_, rfl, p1⟩ := exprUnFst_sound e h1 (.cons v ρ)
  obtain ⟨_, _, _, _, rfl, p2⟩ := exprUnSnd4_sound e1 h2 (.cons v ρ)
  obtain ⟨hTy, hx'⟩ := exprIsVar_sound .zero x hx (.cons v ρ)
  dsimp only [ctrlGroupT] at hTy; cases hTy; exact ⟨rfl, by rw [p1, p2, hx']; rfl⟩

private def exprIsSnd0 {Γ : PCtx} {u : PTy} {t : PTy} (e : HExpr (u :: Γ) t) : Bool :=
  (exprUnSnd e).elim false fun ⟨_, x⟩ => exprIsVar .zero x

private theorem exprIsSnd0_sound {Γ : PCtx} {a b t : PTy} (e : HExpr (.prod a b :: Γ) t)
    (h : exprIsSnd0 e = true) (v : a.denote × b.denote) (ρ : Env Γ) :
    ∃ (ht : t = b), (ht ▸ e).eval (.cons v ρ) = v.2 := by
  cases hOpt : exprUnSnd e with
  | none => simp [exprIsSnd0, hOpt] at h
  | some p =>
      rcases p with ⟨_, x⟩; simp only [exprIsSnd0, hOpt, Option.elim_some] at h
      obtain ⟨_, rfl, p1⟩ := exprUnSnd_sound e hOpt (.cons v ρ)
      obtain ⟨hTy, hx⟩ := exprIsVar_sound .zero x h (.cons v ρ)
      cases hTy; exact ⟨rfl, by rw [p1, hx]; rfl⟩

private def exprCtrlCtrs {Γ : PCtx} {t : PTy} (e : HExpr Γ t) : Option (Σ u, HExpr Γ u) :=
  (exprPair2_4 e).bind fun ⟨_, e4⟩ => exprPair1 e4

private theorem exprCtrlCtrs_sound {Γ : PCtx} {t : PTy} (e : HExpr Γ t) (ht : t = ctrlGroupT)
    {u : PTy} {x : HExpr Γ u} (h : exprCtrlCtrs e = some ⟨u, x⟩) (ρ : Env Γ) :
    ∃ (hu : u = ctrsT), (hu ▸ x).eval ρ = ((ht ▸ e).eval ρ).2.2.2.2.1 := by
  obtain ⟨⟨_, e4⟩, h4, h5⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨rfl, p4⟩ := exprPair2_4_sound e ht h4 ρ
  obtain ⟨rfl, p5⟩ := exprPair1_sound e4 rfl h5 ρ
  exact ⟨rfl, by rw [p5, p4]⟩

private def exprIsIncCtrl {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S)) : {t : PTy} → HExpr Γ t → Bool
  | _, .letE c (.letE e1 b2) =>
      exprIsCtrlOf stv c && exprIsCtrs0 e1 &&
      ((exprCtrlCtrs b2).bind fun ⟨_, cs⟩ => exprPair2 cs).elim false fun ⟨_, r⟩ => exprIsSnd0 r
  | _, _ => false

private def exprIsMkCtrl {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S)) {t : PTy} (e : HExpr Γ t) : Bool :=
  ((exprCtrlCtrs e).bind fun ⟨_, cs⟩ => exprPair2_4 cs).elim false fun ⟨_, r⟩ => exprIsRemOf stv r

private def exprCtrlPresRemB {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S)) {t : PTy} (e : HExpr Γ t) : Bool :=
  exprIsIncCtrl stv e || exprIsMkCtrl stv e

private theorem exprCtrlPresRemB_sound {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S))
    {t : PTy} (e : HExpr Γ t) (ht : t = ctrlGroupT) (ρ : Env Γ)
    (h : exprCtrlPresRemB stv e = true) :
    ((ht ▸ e).eval ρ).2.2.2.2.1.2.2.2.2 = vRemChal (ρ.get stv) := by
  rcases Bool.or_eq_true_iff.mp h with hInc | hMk
  · cases e with
    | letE c b =>
        cases b with
        | letE e1 b2 =>
            simp only [exprIsIncCtrl, Bool.and_eq_true] at hInc
            obtain ⟨⟨hc, he1⟩, hb2⟩ := hInc
            obtain ⟨rfl, hEqC⟩ := exprIsCtrlOf_sound stv c ρ hc
            obtain ⟨rfl, hEq1⟩ := exprIsCtrs0_sound e1 he1 (c.eval ρ) ρ
            obtain ⟨⟨_, cs⟩, ⟨_, r2⟩, hcc, hp2, hr2⟩ := option_bind_elim_true hb2
            let ρ2 := Env.cons (e1.eval (.cons (c.eval ρ) ρ)) (.cons (c.eval ρ) ρ)
            obtain ⟨rfl, hCtrs⟩ := exprCtrlCtrs_sound b2 ht hcc ρ2
            obtain ⟨rfl, hRem⟩ := exprPair2_sound cs rfl hp2 ρ2
            obtain ⟨_, hSnd⟩ := exprIsSnd0_sound r2 hr2 (e1.eval (.cons (c.eval ρ) ρ)) (.cons (c.eval ρ) ρ)
            subst ht; dsimp only [Expr.eval]; rw [← hCtrs, ← hRem, hSnd, hEq1, hEqC]; rfl
        | _ => cases hInc
    | _ => cases hInc
  · obtain ⟨⟨_, cs⟩, ⟨_, r2⟩, hcc, hcr, hr2⟩ := option_bind_elim_true hMk
    obtain ⟨rfl, hCtrs⟩ := exprCtrlCtrs_sound e ht hcc ρ
    obtain ⟨rfl, hRem⟩ := exprPair2_4_sound cs rfl hcr ρ
    rw [← hCtrs, ← hRem]; exact exprIsRemOf_sound stv r2 rfl ρ hr2

/-- Syntactic checker verifying that a state expression preserves `vRemChal` of `stv`
(matches `.var stv`, `incOnState (.var stv)`, and `mkState ... (stRemChal (.var stv)) ...`). -/
private def exprStPresRemB {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S)) {t : PTy} (e : HExpr Γ t) : Bool :=
  exprIsVar stv e || ((exprPair2 e).bind fun ⟨_, p⟩ => exprPair2 p).elim false fun ⟨_, ctrl⟩ => exprCtrlPresRemB stv ctrl

private theorem exprStPresRemB_sound {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S))
    {t : PTy} (e : HExpr Γ t) (ht : t = hndlStateT S) (ρ : Env Γ)
    (h : exprStPresRemB stv e = true) :
    vRemChal ((ht ▸ e).eval ρ) = vRemChal (ρ.get stv) := by
  rcases Bool.or_eq_true_iff.mp h with hV | hP
  · obtain ⟨rfl, hv⟩ := exprIsVar_sound stv e hV ρ; rw [hv]
  · obtain ⟨⟨_, p⟩, ⟨_, ctrl⟩, h1, h2, hc⟩ := option_bind_elim_true hP
    obtain ⟨rfl, p1⟩ := exprPair2_sound e ht h1 ρ
    obtain ⟨rfl, p2⟩ := exprPair2_sound p rfl h2 ρ
    dsimp only [vRemChal]; rw [← p1, ← p2, exprCtrlPresRemB_sound stv ctrl rfl ρ hc]; rfl

private def exprRetPresRemB {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S)) : {t : PTy} → HExpr Γ t → Bool
  | _, .pair _ stE => exprStPresRemB stv stE
  | _, _ => false

private theorem exprRetPresRemB_sound {S : Setup} {Γ : PCtx} (stv : Var Γ (hndlStateT S))
    {t : PTy} (e : HExpr Γ t) (ht : t = .prod keyIndRT (hndlStateT S)) (ρ : Env Γ)
    (h : exprRetPresRemB stv e = true) :
    vRemChal ((ht ▸ e).eval ρ).2 = vRemChal (ρ.get stv) := by
  cases e with
  | pair _ stE =>
      dsimp only [exprRetPresRemB] at h; cases ht
      exact exprStPresRemB_sound stv stE rfl ρ h
  | _ => simp [exprRetPresRemB] at h

/-- Syntactic checker verifying that a `Comp` makes zero right-oracle queries and preserves
`vRemChal` of `stv` on every return path (covers all 10 shared handle arms by `rfl`). -/
private def compRemPresB {C : ChallengerOracle} {S : Setup} :
    {Γ : PCtx} → {t : PTy} → Var Γ (hndlStateT S) → HComp C Γ t → Bool
  | _, _, stv, .ret e => exprRetPresRemB stv e
  | _, _, stv, .bind c body => (c.queries isRightW (fun _ => 0) == 0) && compRemPresB (.succ stv) body
  | _, _, stv, .ite _ a b => compRemPresB stv a && compRemPresB stv b
  | _, _, stv, .caseOpt _ a b => compRemPresB stv a && compRemPresB (.succ stv) b
  | _, _, stv, .caseSum _ a b => compRemPresB (.succ stv) a && compRemPresB (.succ stv) b
  | _, _, _, _ => false

private theorem compRemPresB_sound {C : ChallengerOracle} {S : Setup} :
    ∀ {Γ : PCtx} {t : PTy} (stv : Var Γ (hndlStateT S)) (c : HComp C Γ t)
      (ht : t = .prod keyIndRT (hndlStateT S)) (ρ : Env Γ) {β : Type}
      (k : keyIndRT.denote × (hndlStateT S).denote → RComp C β),
      compRemPresB stv c = true → (∀ v, QB (k v) (vRemChal v.2)) →
      QB ((ht ▸ c).eval ρ >>= k) (vRemChal (ρ.get stv)) := by
  intro Γ t stv c
  induction c with
  | ret e =>
      intro ht ρ β k h hk; subst ht
      rw [← exprRetPresRemB_sound stv e rfl ρ h]
      exact ret_rem_pot (hk (e.eval ρ))
  | bind c body _ ihb =>
      intro ht ρ β k h hk; subst ht
      simp only [compRemPresB, Bool.and_eq_true, beq_iff_eq] at h
      dsimp only [Comp.eval]; rw [bind_assoc]
      exact bind_zero_right_pot (comp_right_zero c h.1 ρ) fun x _ =>
        ihb (.succ stv) rfl (.cons x ρ) k h.2 hk
  | ite _ _ _ iha ihb =>
      intro ht ρ β k h hk; subst ht
      simp only [compRemPresB, Bool.and_eq_true] at h
      exact ite_rem_pot (fun _ => iha stv rfl ρ k h.1 hk) (fun _ => ihb stv rfl ρ k h.2 hk)
  | caseOpt o _ _ ihn ihs =>
      intro ht ρ β k h hk; subst ht
      simp only [compRemPresB, Bool.and_eq_true] at h; dsimp only [Comp.eval]
      cases o.eval ρ with
      | none => exact ihn stv rfl ρ k h.1 hk
      | some x => exact ihs (.succ stv) rfl (.cons x ρ) k h.2 hk
  | caseSum s _ _ ihl ihr =>
      intro ht ρ β k h hk; subst ht
      simp only [compRemPresB, Bool.and_eq_true] at h; dsimp only [Comp.eval]
      cases s.eval ρ with
      | inl x => exact ihl (.succ stv) rfl (.cons x ρ) k h.1 hk
      | inr y => exact ihr (.succ stv) rfl (.cons y ρ) k h.2 hk
  | _ => intro _ _ _ _ h; simp [compRemPresB] at h

private theorem ret_incOn_rem_pot {C : ChallengerOracle} {S : Setup} {Γ : PCtx}
    {r : HExpr Γ keyIndRT} {stv : Var Γ (hndlStateT S)} {ρ : Env Γ}
    {st : St S} (hEq : ρ.get stv = st) {β : Type}
    {k : CResp S → RComp C β} (hk : ∀ v, QB (k v) (vRemChal v.2)) :
    QB ((Comp.ret (I := pqAuthChalIface C) (.pair r (incOnState (vE stv)))).eval ρ >>= k) (vRemChal st) := by
  refine ret_rem_pot ?_; convert hk _ using 1
  simp only [vRemChal, Expr.eval, Env.get, incOnState, incOnCtrl, stCtrl, vE, ActiveProgs.hv, HExt.wk, hEq]

private theorem query_inr_rem_pot {C : ChallengerOracle} {Γ : PCtx}
    (c : C.Tag) (e : HExpr Γ (C.dom c)) (ρ : Env Γ) {β : Type}
    (k : (C.cod c).denote → RComp C β) {m : ℕ} (hm : 0 < m)
    (hk : ∀ y, QB (k ((pqAuthChalIface C).dec (.inr c) (e.eval ρ) y)) (m - 1)) :
    QB ((Comp.query (I := pqAuthChalIface C) (.inr c) e).eval ρ >>= k) m := by
  dsimp only [QB, Comp.eval]; rw [bind_map_left, isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr hm, fun y => hk y⟩

private theorem ret_rem_st_pot {C : ChallengerOracle} {S : Setup} {Γ : PCtx}
    {τ₁ τ₂ : PTy} {β : Type} {e₁ : HExpr Γ τ₁} {e₂ : HExpr Γ τ₂}
    {stv : Var Γ (hndlStateT S)} {ρ : Env Γ} {st : St S}
    {k : τ₁.denote × ℕ × τ₂.denote → RComp C β}
    (hEq : ρ.get stv = st) (hk : ∀ res, QB (k res) res.2.1) :
    QB ((Comp.ret (I := pqAuthChalIface C)
      (.pair e₁ (.pair (stRemChal (vE stv)) e₂))).eval ρ >>= k) (vRemChal st) :=
  ret_rem_pot (by
    simpa [Expr.eval, Env.get, stRemChal, stCtrs, stCtrl, vE, ActiveProgs.hv, HExt.wk, hEq, vRemChal]
      using hk _)

private theorem decRem_rem_pot {C : ChallengerOracle} {S : Setup} {Γ : PCtx} {τ : PTy} {β : Type}
    {stv : Var Γ (hndlStateT S)} {f : Var (.nat :: Γ) .nat → HComp C (.nat :: Γ) τ}
    {ρ : Env Γ} {st : St S} {k : τ.denote → RComp C β}
    (hEq : ρ.get stv = st)
    (hPos : (Expr.lt (.nat 0) (stRemChal (vE stv))).eval ρ = true)
    (hBody : 0 < vRemChal st → QB ((f .zero).eval (.cons (vRemChal st - 1) ρ) >>= k) (vRemChal st)) :
    QB ((letV (.sub (stRemChal (vE stv)) (.nat 1)) f).eval ρ >>= k) (vRemChal st) := by
  have hLt : 0 < vRemChal st := by
    simpa [Expr.eval, stRemChal, stCtrs, stCtrl, vE, ActiveProgs.hv, HExt.wk, hEq, vRemChal] using hPos
  refine letV_rem_pot_eq fun rem' hRem => ?_
  have hR : rem' = vRemChal st - 1 := by
    simpa [Expr.eval, stRemChal, stCtrs, stCtrl, vE, ActiveProgs.hv, HExt.wk, hEq, vRemChal] using hRem
  subst hR; exact hBody hLt

private abbrev InitPlugPot {C : ChallengerOracle} {S : Setup} (plug : InitPlugT C S) (st : St S) : Prop :=
  ∀ {Δ} (stv : Var Δ (hndlStateT S)) buv d1 d2 d3 d4? (ρ : Env Δ) {β : Type}
    (k : Option (Bytes × drKeyT.denote × ℕ × List prfCacheEntryT.denote) → RComp C β),
    ρ.get stv = st →
    (∀ res?, QB (k res?) (match res? with | none => vRemChal st | some (_, _, rem', _) => rem')) →
    QB ((plug stv buv d1 d2 d3 d4?).eval ρ >>= k) (vRemChal st)

private abbrev DecPlugPot {C : ChallengerOracle} {S : Setup} (plug : DecPlugT C S) (st : St S) : Prop :=
  ∀ {Δ} (stv : Var Δ (hndlStateT S)) bv hv0 d1 d2 d3 d4? (ρ : Env Δ) {β : Type}
    (k : Option drKeyT.denote × ℕ × List prfCacheEntryT.denote → RComp C β),
    ρ.get stv = st → (∀ res, QB (k res) res.2.1) →
    QB ((plug stv bv hv0 d1 d2 d3 d4?).eval ρ >>= k) (vRemChal st)

/-- Generic `initiateCoreC` right-query potential step. -/
private theorem initiateCoreC_rem_pot {C : ChallengerOracle} {S : Setup} {b : QueryBudget}
    (isOpk : Bool) {qT : PTy}
    {mkSid : ∀ {Δ}, HExpr Δ qT → HExpr Δ (sidT S)}
    {getU : ∀ {Δ}, HExpr Δ qT → HExpr Δ (FinT S.N_id)}
    {getBu : ∀ {Δ}, HExpr Δ qT → HExpr Δ bundleT}
    {plug : InitPlugT C S} (st : St S) (hPlug : InitPlugPot plug st)
    (q : qT.denote) (qRaw : (keyIndQT S).denote) {β : Type}
    (k : CResp S → RComp C β) (hk : ∀ v, QB (k v) (vRemChal v.2)) :
    QB ((initiateCoreC S b isOpk mkSid getU getBu plug).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k)
      (vRemChal st) := by
  let hN {Δ} {stv : Var Δ (hndlStateT S)} {ρ : Env Δ} {P : Prop}
      (hEq : ρ.get stv = st := by rfl) (_ : P) :
      QB ((Comp.ret (I := pqAuthChalIface C) (.pair rNone (incOnState (vE stv)))).eval ρ >>= k)
        (vRemChal st) := ret_incOn_rem_pot hEq hk
  dsimp only [initiateCoreC]
  refine guardOnline_rem_pot hk (letV_rem_pot fun _ => letV_rem_pot fun _ => ite_rem_pot (fun _ => ?_) hN)
  refine caseOptV_rem_pot hN fun _ _ => bindZ fun _ => bindZ fun _ => bindZ fun _ =>
    ite_rem_pot (fun _ => letV_rem_pot fun _ => bindZ fun _ => bindZ fun _ =>
      ite_rem_pot (fun _ =>
        bindZ fun _ => bindZ fun _ => bindZ fun _ => bindZ fun _ => bindZ fun _ => bindZ fun _ =>
        bindV_rem_pot (hPlug _ _ _ _ _ _ _ _ rfl fun res? =>
          caseOptV_rem_pot (fun h => by cases res? <;> [exact ret_incOn_rem_pot rfl hk; cases h]) fun r h => by
            cases res? with
            | none => cases h
            | some _ =>
                cases h
                refine letV_rem_pot fun _ => letV_rem_pot fun _ => letV_rem_pot_eq fun rem' hRem =>
                  letV_rem_pot fun _ => letV_rem_pot fun _ => bindZ fun _ =>
                  letV_rem_pot fun _ => letV_rem_pot fun _ => ret_rem_pot ?_
                have hR : rem' = r.2.2.1 := hRem; subst hR; exact hk _)) hN) hN

/-- Generic `acceptCoreC` right-query potential step. -/
private theorem acceptCoreC_rem_pot {C : ChallengerOracle} {S : Setup} {b : QueryBudget}
    (isOpk : Bool) {qT : PTy}
    {mkSid : ∀ {Δ}, HExpr Δ qT → HExpr Δ (sidT S)}
    {getK : ∀ {Δ}, HExpr Δ qT → HExpr Δ (FinT S.N_id)}
    {getJ : ∀ {Δ}, HExpr Δ qT → HExpr Δ (FinT S.N_recv)}
    {getOL : ∀ {Δ}, HExpr Δ qT → HExpr Δ .nat}
    {getHdr : ∀ {Δ}, HExpr Δ qT → HExpr Δ hdrT}
    {plug : DecPlugT C S} (st : St S) (hPlug : DecPlugPot plug st)
    (q : qT.denote) (qRaw : (keyIndQT S).denote) {β : Type}
    (k : CResp S → RComp C β) (hk : ∀ v, QB (k v) (vRemChal v.2)) :
    QB ((acceptCoreC S b isOpk mkSid getK getJ getOL getHdr plug).eval (.cons q (.cons st (.cons qRaw .nil))) >>= k)
      (vRemChal st) := by
  let hN {Δ} {stv : Var Δ (hndlStateT S)} {ρ : Env Δ} {P : Prop}
      (hEq : ρ.get stv = st := by rfl) (_ : P) :
      QB ((Comp.ret (I := pqAuthChalIface C) (.pair rNone (incOnState (vE stv)))).eval ρ >>= k)
        (vRemChal st) := ret_incOn_rem_pot hEq hk
  dsimp only [acceptCoreC]
  refine guardOnline_rem_pot hk (letV_rem_pot fun _ => letV_rem_pot fun _ => letV_rem_pot fun _ =>
    letV_rem_pot fun _ => letV_rem_pot fun _ =>
    ite_rem_pot (fun _ => bindZ fun _ =>
      ite_rem_pot (fun _ =>
        caseOptV_rem_pot hN fun _ _ => caseOptV_rem_pot hN fun _ _ =>
        letV_rem_pot fun _ => caseOptV_rem_pot hN fun _ _ =>
        ite_rem_pot (fun _ => bindZ fun _ =>
          ite_rem_pot (fun _ =>
            bindZ fun _ => bindZ fun _ => bindZ fun _ =>
            bindZ (h0 := by cases isOpk <;> rfl) fun _ =>
            ite_rem_pot (fun _ =>
              bindV_rem_pot (hPlug _ _ _ _ _ _ _ _ _ rfl fun decRes =>
                letV_rem_pot_eq fun rem' hRem => letV_rem_pot fun _ =>
                  caseOptV_rem_pot
                    (fun _ => by have hR : rem' = decRes.2.1 := hRem; subst hR; exact ret_rem_pot (hk _))
                    (fun _ _ => letV_rem_pot fun _ => bindZ fun _ => letV_rem_pot fun _ => by
                      have hR : rem' = decRes.2.1 := hRem; subst hR; exact ret_rem_pot (hk _))))
              hN) hN) hN) hN) hN)

private theorem initPlug_none_rem_pot {C : ChallengerOracle} {S : Setup} {Δ : PCtx}
    (st : St S) (stv : Var Δ (hndlStateT S)) (buv : Var Δ bundleT)
    (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) {β : Type}
    (k : Option (Bytes × drKeyT.denote × ℕ × List prfCacheEntryT.denote) → RComp C β)
    (hEq : ρ.get stv = st)
    (hk : ∀ res?, QB (k res?) (match res? with | none => vRemChal st | some (_, _, rem', _) => rem')) :
    QB ((bindV (C := C) sampBytes32 fun coins =>
      bindV (qPrim .kemEncaps (.pair (buPqspkB (vE buv)) (vE coins))) fun enc? =>
      caseOptV (vE enc?) (.ret .none) fun p =>
      letV (.fst (vE p)) fun ss =>
      bindV (deriveRealHkdfC (wkV d1) (wkV d2) (wkV d3) ss (wkV d4?)) fun dk =>
      .ret (.some (.pair (.snd (vE p)) (.pair (vE dk)
        (.pair (stRemChal (vE stv)) (stPrfCache (vE stv))))))).eval ρ >>= k) (vRemChal st) :=
  bindZ fun _ => bindZ fun _ => caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ =>
  letV_rem_pot fun _ => bindZ fun _ =>
    ret_rem_pot (by simpa [Expr.eval, Env.get, stRemChal, stCtrs, stCtrl, vE, ActiveProgs.hv,
      HExt.wk, hEq, vRemChal] using hk (some _))

private theorem decPlug_kemDecaps_rem_pot {C : ChallengerOracle} {S : Setup} {Δ : PCtx}
    (st : St S) (stv : Var Δ (hndlStateT S)) (bv : Var Δ spkEntryT)
    (hv0 : Var Δ hdrT) (d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) {β : Type}
    (k : Option drKeyT.denote × ℕ × List prfCacheEntryT.denote → RComp C β)
    (hEq : ρ.get stv = st) (hk : ∀ res, QB (k res) res.2.1) :
    QB ((bindV (C := C) (qPrim .kemDecaps (.pair (sePqSk (vE bv)) (hdKemCt (vE hv0)))) fun ss? =>
      caseOptV (vE ss?) (.ret (.pair .none (.pair (stRemChal (vE stv)) (stPrfCache (vE stv))))) fun ss =>
      bindV (deriveRealHkdfC (wkV d1) (wkV d2) (wkV d3) ss (wkV d4?)) fun dk =>
      .ret (.pair (.some (vE dk)) (.pair (stRemChal (vE stv)) (stPrfCache (vE stv))))).eval ρ >>= k) (vRemChal st) :=
  bindZ fun _ => caseOptV_rem_pot (fun _ => ret_rem_st_pot hEq hk)
    (fun _ _ => bindZ fun _ => ret_rem_st_pot hEq hk)

private theorem kemCcaInitPlug_rem_pot {S : Setup} {b : QueryBudget} (st : St S) :
    InitPlugPot (kemCcaInitPlug S b) st := fun stv buv d1 d2 d3 d4? ρ _ k hEq hk => by
  dsimp only [kemCcaInitPlug]
  refine caseOptV_rem_pot (fun _ => initPlug_none_rem_pot st stv buv d1 d2 d3 d4? ρ k hEq hk)
    (fun _ _ => letV_rem_pot fun _ => caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ =>
      letV_rem_pot fun _ => letV_rem_pot fun _ => bindZ fun _ =>
        ret_rem_pot (by simpa [Expr.eval, Env.get, stRemChal, stCtrs, stCtrl, vE, ActiveProgs.hv,
          HExt.wk, hEq, vRemChal] using hk (some _)))

private theorem kemCcaDecPlug_rem_pot {S : Setup} {b : QueryBudget} (st : St S) :
    DecPlugPot (kemCcaDecPlug S b) st := fun stv bv hv0 d1 d2 d3 d4? ρ _ k hEq hk => by
  dsimp only [kemCcaDecPlug]
  refine caseOptV_rem_pot (fun _ => ite_rem_pot (fun _ => ite_rem_pot (fun hPos =>
    decRem_rem_pot hEq hPos fun hLt =>
      bindV_rem_pot (query_inr_rem_pot (C := Wire.kemCcaOracle) () _ _ _ hLt fun _ =>
        caseOptV_rem_pot (fun _ => ret_rem_pot (hk _)) (fun _ _ => bindZ fun _ => ret_rem_pot (hk _))))
    (fun _ => ret_rem_st_pot hEq hk))
    (fun _ => decPlug_kemDecaps_rem_pot st stv bv hv0 d1 d2 d3 d4? ρ k hEq hk))
    (fun _ _ => letV_rem_pot fun _ => bindZ fun _ => ret_rem_st_pot hEq hk)

private theorem evalSlotKdfPrfC_rem_pot {S : Setup} {b : QueryBudget} {Δ : PCtx}
    (st : St S) (stv : Var Δ (hndlStateT S)) (bIdx sMin : Var Δ .nat)
    (randSs d1 d2 d3 : Var Δ (PB 32)) (d4? : Var Δ (.opt (PB 32))) (ρ : Env Δ) {β : Type}
    (k : drKeyT.denote × ℕ × List prfCacheEntryT.denote → RComp Wire.hkdfPrfOracle β)
    (hEq : ρ.get stv = st) (hk : ∀ res, QB (k res) res.2.1) :
    QB ((evalSlotKdfPrfC S b stv bIdx sMin randSs d1 d2 d3 d4? :
      HComp Wire.hkdfPrfOracle _ _).eval ρ >>= k) (vRemChal st) := by
  dsimp only [evalSlotKdfPrfC]
  refine ite_rem_pot (fun _ => caseOptV_rem_pot (fun _ => bindZ fun _ => ret_rem_st_pot hEq hk)
    (fun _ _ => ret_rem_st_pot hEq hk))
    (fun _ => ite_rem_pot (fun _ => ite_rem_pot (fun hPos =>
      decRem_rem_pot hEq hPos fun hLt =>
        bindV_rem_pot (caseOptV_rem_pot
          (fun _ => query_inr_rem_pot (C := Wire.hkdfPrfOracle) false _ _ _ hLt fun _ => ret_rem_pot (hk _))
          (fun _ _ => query_inr_rem_pot (C := Wire.hkdfPrfOracle) true _ _ _ hLt fun _ => ret_rem_pot (hk _))))
      (fun _ => bindZ fun _ => ret_rem_st_pot hEq hk))
      (fun _ => bindZ fun _ => ret_rem_st_pot hEq hk))

private theorem hkdfPrfInitPlug_rem_pot {S : Setup} {b : QueryBudget} (st : St S) :
    InitPlugPot (hkdfPrfInitPlug S b) st := fun stv buv d1 d2 d3 d4? ρ _ k hEq hk => by
  dsimp only [hkdfPrfInitPlug]
  refine caseOptV_rem_pot (fun _ => initPlug_none_rem_pot st stv buv d1 d2 d3 d4? ρ k hEq hk)
    (fun _ _ => letV_rem_pot fun _ => caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ =>
      letV_rem_pot fun _ => caseOptV_rem_pot (fun _ => ret_rem_pot (hk none)) fun _ _ =>
      letV_rem_pot fun _ => letV_rem_pot fun _ => letV_rem_pot fun _ =>
      bindV_rem_pot (evalSlotKdfPrfC_rem_pot st _ _ _ _ _ _ _ _ _ _ hEq fun _ => ret_rem_pot (hk (some _))))

private theorem hkdfPrfDecPlug_rem_pot {S : Setup} {b : QueryBudget} (st : St S) :
    DecPlugPot (hkdfPrfDecPlug S b) st := fun stv bv hv0 d1 d2 d3 d4? ρ _ k hEq hk => by
  dsimp only [hkdfPrfDecPlug]
  refine caseOptV_rem_pot (fun _ => decPlug_kemDecaps_rem_pot st stv bv hv0 d1 d2 d3 d4? ρ k hEq hk)
    (fun _ _ => letV_rem_pot fun _ => letV_rem_pot fun _ => letV_rem_pot fun _ =>
      bindV_rem_pot (evalSlotKdfPrfC_rem_pot st _ _ _ _ _ _ _ _ _ _ hEq fun _ => ret_rem_pot (hk _)))

private theorem simulateQ_rem_pot {C : ChallengerOracle} {S : Setup}
    (handle : HComp C [hndlStateT S, keyIndQT S] (.prod keyIndRT (hndlStateT S)))
    (hStep : ∀ (st : St S) (q : KeyIndQuery S) {β : Type} (k : CResp S → RComp C β),
        (∀ v, QB (k v) (vRemChal v.2)) →
        QB (handle.eval (.cons st (.cons ((pqKeyIndCodec S).qenc q) .nil)) >>= k) (vRemChal st)) :
    ∀ {α β : Type} (oa : OracleComp (unifSpec + keyIndSpec S) α)
      (st : St S) (k : α × St S → RComp C β),
      (∀ p, QB (k p) (vRemChal p.2)) →
      QB ((simulateQ (handlerImpl (C := pqKeyIndCodec S) handle) oa).run st >>= k) (vRemChal st) := by
  intro α β oa
  induction oa using OracleComp.inductionOn with
  | pure a => intro st k hk; simpa [simulateQ_pure] using hk (a, st)
  | query_bind q _ ih =>
      intro st k hk
      rw [simulateQ_query_bind, StateT.run_bind, bind_assoc]
      rcases q with u | t
      · have hL : ((handlerImpl (C := pqKeyIndCodec S) handle) (.inl u)).run st =
            (fun r => (r, st)) <$>
              (liftM ((SignalPqxdh.PrimBaseSpec + C.spec).query (.inl (.inl u))) :
                RComp C (unifSpec.Range u)) := by
          change (StateT.lift ((pqAuthChalIface C).fwdU u)).run st = _
          rw [StateT.run_lift]; simp [map_eq_bind_pure_comp]
        simp only [monadLift_self, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        dsimp only [QB]; rw [hL, bind_map_left, isQueryBoundP_query_bind_iff]
        exact ⟨Or.inl (by simp), fun r => ih r st k hk⟩
      · simp only [monadLift_self, OracleQuery.input_query, OracleQuery.cont_query, id_eq]
        dsimp only [handlerImpl, StateT.run, StateT.mk]
        simp only [bind_assoc, pure_bind]
        exact hStep st t _ fun v => ih ((pqKeyIndCodec S).rdec t v.1) v.2 k hk

private theorem genericRed_eval_right_bound {C : ChallengerOracle} {In : PTy}
    (S : Setup) (b : QueryBudget) (useChal roMode allowRevealDh hybridCheck : Bool)
    (initC : HComp C [In] (.prod .unit (hndlStateT S)))
    {initPlug : InitPlugT C S} {decPlug : DecPlugT C S} (Q : ℕ) (x : In.denote)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (hInit0 : initC.queries isRightW (fun _ => 0) = 0)
    (hRem0 : ∀ p₀ ∈ support (initC.eval (.cons x .nil)), vRemChal p₀.2 = Q)
    (hInitPot : ∀ st, InitPlugPot initPlug st) (hDecPot : ∀ st, DecPlugPot decPlug st) :
    QB ((CostedReduction.mk (hndlStateT S) initC
        (activeHandleC (C := C) S b useChal roMode allowRevealDh initPlug decPlug)
        (hndlFinishC S b hybridCheck) :
        CostedReduction pqAtomicOps (pqAuthChalIface C) (keyIndSpec S) (pqKeyIndCodec S) In .unit .bool .bool).eval A x) Q := by
  have hFin0 : ∀ p : Bool × St S,
      QB ((hndlFinishC (C := C) S b hybridCheck).eval (.cons p.2 (.cons p.1 .nil))) (vRemChal p.2) := fun p =>
    (comp_right_zero (hndlFinishC (C := C) S b hybridCheck) rfl _).mono (Nat.zero_le _)
  unfold CostedReduction.eval CostedReduction.impl
  refine bind_zero_right_pot (comp_right_zero initC hInit0 _) fun p₀ hp₀ => ?_
  rw [← hRem0 p₀ hp₀]
  refine simulateQ_rem_pot (C := C) _ (fun st q β k hk => ?_) (A p₀.1) p₀.2 _ hFin0
  have hDisp := dispatchKeyIndQ_eval (I := pqAuthChalIface C) S
    (initPrinArm S b) (corruptIKArm S b) (genSpkArm S b useChal) (genOPKArm S b)
    (activeInitOpkC S b initPlug) (activeInitNoOpkC S b initPlug)
    (activeAcceptOpkC S b decPlug) (activeAcceptNoOpkC S b decPlug)
    (testSessionArm S b) (roQueryArm S roMode) (revealDhSecretsArm S b allowRevealDh)
    (revealSessionKeyArm S b) (registerKeyArm S b) (revealSpkSkArm S b) st q
  refine Eq.mp (congrArg (fun m => QB (m >>= k) (vRemChal st)) hDisp.symm) ?_
  cases q with
  | initPrin _ | corruptIK _ | genOPK _ _ _ | testSession _ | revealSessionKey _
  | registerKey _ | revealSpkSk _ _ =>
      exact compRemPresB_sound (.succ .zero) _ rfl _ k rfl hk
  | genSPK _ _ => exact compRemPresB_sound (.succ .zero) _ rfl _ k (by cases useChal <;> rfl) hk
  | roQuery _ => exact compRemPresB_sound (.succ .zero) _ rfl _ k (by cases roMode <;> rfl) hk
  | revealDhSecrets => exact compRemPresB_sound (.succ .zero) _ rfl _ k (by cases allowRevealDh <;> rfl) hk
  | initiateOPK _ _ _ => exact initiateCoreC_rem_pot true st (hInitPot st) _ _ k hk
  | initiateNoOPK _ _ _ => exact initiateCoreC_rem_pot false st (hInitPot st) _ _ k hk
  | acceptOPK _ _ _ _ => exact acceptCoreC_rem_pot true st (hDecPot st) _ _ k hk
  | acceptNoOPK _ _ _ _ => exact acceptCoreC_rem_pot false st (hDecPot st) _ _ k hk

theorem hndlKemCcaClampedRed_eval_qDec_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool)
    (x : Bytes × Bytes × Bytes) :
    ((hndlKemCcaClampedRed S b roMode allowRevealDh hybridCheck).eval A x).IsQueryBoundP
      (fun q => q.isRight = true) (hndlKemDecQueryBudget S b) :=
  genericRed_eval_right_bound (C := Wire.kemCcaOracle) S b true roMode allowRevealDh hybridCheck
    (hndlKemCcaClampedInitC S b) (initPlug := kemCcaInitPlug S b) (decPlug := kemCcaDecPlug S b)
    (hndlKemDecQueryBudget S b) x A rfl
    (fun p₀ hp₀ => by
      dsimp only [hndlKemCcaClampedInitC, letV, bindV, Comp.eval] at hp₀
      repeat (obtain ⟨_, -, hp₀⟩ := (mem_support_bind_iff _ _ _).1 hp₀)
      have hp₀' := (mem_support_pure_iff _ _).1 hp₀; subst hp₀'; rfl)
    kemCcaInitPlug_rem_pot kemCcaDecPlug_rem_pot

theorem hndlHkdfPrfActiveRed_eval_qPrf_bound (S : Setup) (b : QueryBudget)
    (roMode allowRevealDh hybridCheck : Bool)
    (A : Unit → OracleComp (unifSpec + keyIndSpec S) Bool) :
    ((hndlHkdfPrfActiveRed S b roMode allowRevealDh hybridCheck).eval A ()).IsQueryBoundP
      (fun q => q.isRight = true) (hndlHkdfPrfQueryBudget S b) :=
  genericRed_eval_right_bound (C := Wire.hkdfPrfOracle) S b false roMode allowRevealDh hybridCheck
    (hndlHkdfPrfInitC S b) (initPlug := hkdfPrfInitPlug S b) (decPlug := hkdfPrfDecPlug S b)
    (hndlHkdfPrfQueryBudget S b) () A rfl
    (fun p₀ hp₀ => by
      dsimp only [hndlHkdfPrfInitC, bindV, Comp.eval] at hp₀
      repeat (obtain ⟨_, -, hp₀⟩ := (mem_support_bind_iff _ _ _).1 hp₀)
      have hp₀' := (mem_support_pure_iff _ _).1 hp₀; subst hp₀'; rfl)
    hkdfPrfInitPlug_rem_pot hkdfPrfDecPlug_rem_pot

end ExactQueryBounds

end Computational.Proofs.Hndl.WordRAM.Pqxdh.ActiveFitsQueries
