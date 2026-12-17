/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonTouchedAt -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.PqTagCap2ShcrChCDClosed -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompXBCongrA
import Computational.Proofs.WordRAM.Form1.Pqxdh.AuthCoreKReach

/-! # Canonical `KeyInd.shcr` Counting-Schema Leaves (`PqCanonKiShcrLeaves`) -/

public section

set_option autoImplicit false

open Computational.Proofs.SignalPqxdh.AtomicLift (exprRename)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.KeyInd1KeyKindProgs (shcr1KeyKindBaseInit)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (emptyRoAvlE)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlEmptyE
  dfltB192E dfltDrKeyE)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC compReq)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompXBExact (exactX)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode exprExtra)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.Phase (LayoutOK)
open Computational.Proofs.WordRAM.Compile.PqMFTable (pqEMF pqEMF_opTableOKSize
  pqMFOpB_covers)
open Computational.Proofs.WordRAM.Compile.PqMFTightKeyInd (canonKiShcrH_phase_bounds)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn queriesIn_reSampC reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonWidths
  ansBridgeReSamp canonAuthPrimC tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (pqECNatAuthPrim)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativePrimAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (pqBaseSampFn)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampFixedE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndArmLeaves (kiPrJ kiPrWS)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKeyIndExec (primAnsHonest_shortAnsAt)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonKiShcrHR2)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (keyIndAnsCap)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (layEnc_le_of_shortAnsAt
  pqECNatReSampG_sampX)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (PrimAnsHonest keyIndNIO
  pqPrimAnsBudget)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqPrimToAuthC)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthPrimAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (pqAuthPrimQuerySer)
open MainSecurity (ShortAnsAt wordsFor)
open ReductionDsl (Comp Env Expr Iface Ops PB PTag Sig Ty pqAtomicOps pqAtomicSig
  pqPrimIface)
open SignalPqxdh (Bytes QueryBudget Setup primSpec)
open SignalPqxdh.Costed (AuthPTag pqAuthPrimIface)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec)

theorem kiShcr_hw0 {w : Nat} (hw : 64 ≤ w) : 0 < w := by omega

@[expose] def kiShcrFB (w n : Nat) : Nat := wordsFor w (keyIndNIO n) + 2
@[expose] def kiShcrHB (w n : Nat) : Nat := kiShcrFB w n + 3 + 2000000

theorem kiShcr_layoutOK_all (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w) (n : Nat) :
    let R := canonKiShcrHR2 S b w (kiShcr_hw0 hw)
    let EC := pqECNatAuthPrim w (kiShcr_hw0 hw) keyIndAnsCap
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC R.init) ∧
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC R.handlePre) ∧
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC R.chDone) ∧
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC R.resume) ∧
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC R.handlePost) ∧
    LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 (compReq (pqEMF w) EC R.finish) := by
  obtain ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6⟩ :=
    canonKiShcrH_phase_bounds (cap := keyIndAnsCap) S b hw
  have mk : ∀ {r}, r ≤ 2000000 → LayoutOK (kiShcrFB w n) (kiShcrHB w n) 3 r := fun _ => by
    dsimp only [kiShcrHB]
    exact ⟨by decide, by omega, by omega⟩
  exact ⟨mk (h1.trans (by decide)), mk (h2.trans (by decide)), mk (h3.trans (by decide)),
    mk (h4.trans (by decide)), mk (h5.trans (by decide)), mk (h6.trans (by decide))⟩

@[expose] def KiPrimInlTag (W : CanonWidths) (g : AuthPTag) : Prop :=
  CanonAuthPTag W g ∧ ∃ t : PTag, g = .inl t

theorem keyIndNativePrimAns_iff_nativeAnsA {W : CanonWidths} {cap : Nat} {g : AuthPTag}
    (hg : KiPrimInlTag W g) (x : (pqAuthPrimIface.dom g).denote) (y : (pqAuthPrimIface.cod g).denote) :
    keyIndNativePrimAns cap g x y ↔ pqAuthPrimAnsBridge.nativeAnsA cap g x y := by
  obtain ⟨_, _, rfl⟩ := hg
  exact Iff.rfl

theorem queriesIn_canonKiPrim (W : CanonWidths) (f : SampFn pqAuthPrimIface)
    {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqPrimIface Γ t) :
    QueriesIn (I := reSampI pqAuthPrimIface f) (KiPrimInlTag W)
      (reSampC f (canonAuthPrimC W (pqPrimToAuthC c))) := by
  refine (queriesIn_reSampC f (KiPrimInlTag W) _).mpr ?_
  induction c with
  | ret _ | sample _ _ => trivial
  | query t0 _ => cases t0 <;> exact ⟨by simp [CanonAuthPTag], _, rfl⟩
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 => exact ⟨i1, i2⟩
  | iter _ _ _ i | findM _ _ _ i | anyM _ _ _ i | mapM _ _ _ i
  | consumeFirstM _ _ _ _ i | foldM _ _ _ _ i => exact i

theorem compQFit_of_queriesIn {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} (A : AnsPred I) {U : I.Tag → Prop}
    {Γ : List (Ty S_sig)} {t : Ty S_sig} (cm : Comp O I Γ t)
    (hQ : QueriesIn U cm) (ρ : Env Γ) : compQFit A (fun g _ => U g) cm ρ :=
  Compile.CompXBCongrA.compQFit_of_queriesIn A cm hQ ρ

theorem pqAuthPrim_gsuppFiniteAll (f : SampFn pqAuthPrimIface) (cap : Nat) :
    GsuppFiniteAll (reSampI pqAuthPrimIface f)
      ((ansBridgeReSamp pqAuthPrimAnsBridge f).nativeAnsA cap) :=
  AuthCoreKReach.pqAuthPrim_gsuppFiniteAll f cap

private theorem exactX_bind_le {S_sig : Sig} {O : Ops S_sig} {ι : Type} {T : OracleSpec ι}
    {I : Iface S_sig T} {A : AnsPred I} {E : ExtCode O} {EC : ExtCodeC O I}
    {Γ : List (Ty S_sig)} {a b0 : Ty S_sig} {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b0}
    {ρ : Env Γ} {m n : Nat} (hc : exactX A E EC c ρ ≤ m)
    (hk : ∀ x ∈ gsupp I A (wireEval c ρ), exactX A E EC k (.cons x ρ) ≤ n) :
    exactX A E EC (.bind c k) ρ ≤ m + n :=
  Nat.add_le_add hc (csSup_le' fun _ ⟨x, hx, hfx⟩ => hfx ▸ hk x hx)

theorem kiShcr_exactX_cd_eq_zero (S : Setup) (b : QueryBudget) {w : Nat} (hw0 : 0 < w)
    (A : AnsPred (kiPrJ w hw0)) (E : ExtCode pqAtomicOps) (EC : ExtCodeC pqAtomicOps (kiPrJ w hw0))
    (s : (canonKiShcrHR2 S b w hw0).σ.denote) (bb : Bool) :
    exactX A E EC (canonKiShcrHR2 S b w hw0).chDone (.cons s (.cons bb .nil)) = 0 :=
  Nat.eq_zero_of_le_zero <| exactX_bind_le (m := 0) (n := 0) le_rfl fun _ _ =>
    exactX_bind_le (m := 0) (n := 0) le_rfl fun _ _ => le_rfl

theorem kiShcr_exactX_init_le (S : Setup) (b : QueryBudget) {w : Nat} (hw : 64 ≤ w)
    (A : AnsPred (kiPrJ w (kiShcr_hw0 hw))) (cap : Nat) (x : Bytes × Bytes) :
    exactX (I := kiPrJ w (kiShcr_hw0 hw)) A (pqEMF w) (pqECNatAuthPrim w (kiShcr_hw0 hw) cap)
      (canonKiShcrHR2 S b w (kiShcr_hw0 hw)).init (.cons x .nil) ≤
        (38 * x.1.length + 66) + (38 * x.2.length + 66) + 408024 := by
  let hw0 := kiShcr_hw0 hw
  let E := pqEMF w
  let EC := pqECNatAuthPrim w hw0 cap
  have hTake : ∀ (k : ℕ+) (bs : Bytes), E.opX (.pbytesTakeK k k) bs = 38 * bs.length + 66 :=
    fun _ _ => congrArg (38 * · + 66) (List.length_map _)
  have hSmp : ∀ {Γ} {s : (kiPrJ w hw0).smp.Samp} {e : Expr pqAtomicOps Γ ((kiPrJ w hw0).smp.sDom s)}
      {ρ : Env Γ}, exprExtra E e ρ = 0 →
      exactX A E EC (ReductionDsl.Comp.sample (O := pqAtomicOps) (I := kiPrJ w hw0) s e) ρ ≤ 6 := fun {_ s e ρ} he => by
    change exprExtra E e ρ + EC.sampX s (e.eval ρ) ≤ 6
    rw [he, Nat.zero_add]
    exact (pqECNatReSampG_sampX (I := pqAuthPrimIface) w hw0 (pqBaseSampFn w hw0) rfl
      (pqAuthPrimQuerySer (w := w) hw0) (fun _ => cap) s (e.eval ρ)).le
  have hRet0 : ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (ρ : Env Γ) {m}, exprExtra E e ρ = 0 →
      exactX A E EC (.ret e) ρ ≤ m := fun _ _ _ h => h.le.trans (Nat.zero_le _)
  refine exactX_bind_le (m := (38 * x.1.length + 66) + (38 * x.2.length + 66)) (n := 408024)
    (by change exprExtra E (clampFixedE (.prod (PB 1568) (PB 3168)) .v0) (.cons x .nil) ≤ _
        simp only [clampFixedE, exprExtra, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0, ReductionDsl.Env.get, Nat.zero_add, hTake]
        exact le_rfl) fun _ _ =>
    exactX_bind_le (m := 24) (n := 408000) (by
      unfold shcr1KeyKindBaseInit
      dsimp only
      split_ifs
      · exact (exactX_bind_le (m := 6) (n := 0) (hSmp rfl) fun _ _ => hRet0 _ _ (by
          simp [exprRename, SignalPqxdh.AtomicLift.mapExpr,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptyStE,
            _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, exprExtra])).trans (by decide)
      · exact exactX_bind_le (m := 6) (n := 18) (hSmp rfl) fun _ _ =>
          exactX_bind_le (m := 6) (n := 12) (hSmp rfl) fun _ _ =>
            exactX_bind_le (m := 6) (n := 6) (hSmp rfl) fun _ _ => hRet0 _ _ (by
              simp [exprRename, SignalPqxdh.AtomicLift.mapExpr,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.emptyStE,
                _root_.SignalPqxdh.Security.ReductionDsl.KeyInd.v, exprExtra])) fun _ _ => by
      have hop := pqEMF_opTableOKSize w hw
      have hsum : E.opX (.bytesLit 192 []) () + 3 * E.opX (.pbytesLit 32 []) () ≤ 408000 :=
        (Nat.add_le_add (hop (.bytesLit 192 []) (pqMFOpB_covers w hw _ (by decide)) ())
          (Nat.mul_le_mul_left 3 (hop (.pbytesLit 32 []) (pqMFOpB_covers w hw _ (by decide)) ()))).trans
          (by dsimp only [Compile.PqDynSites.pqSz]; decide)
      change exprExtra E (.pair (.fst .v0) (.pair (.snd .v0) emptyRoAvlE)) _ ≤ 408000
      dsimp only [emptyRoAvlE, avlEmptyE, dfltB192E, dfltDrKeyE,
        SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs.aop, exprExtra, ReductionDsl.Expr.eval, ReductionDsl.Expr.v0]
      omega

theorem kiShcr_shortAns_to_nativeAnsA {w : Nat} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    ∀ (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote) (y : (pqAuthPrimIface.cod g).denote),
      KiPrimInlTag tightWidths g →
      ShortAnsAt (wireSpec (kiPrJ w hw0)) (pqPrimAnsBudget ∘ (kiPrWS w hw0).wireIso.toQ) ⟨g, x⟩ y →
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x y := by
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  intro g x y ⟨_, t, hg⟩ hSA
  subst hg
  exact (layEnc_le_of_shortAnsAt (ansBridgeReSamp pqAuthPrimAnsBridge (pqBaseSampFn w hw0)) hSA).trans
    (by cases t <;> exact le_rfl)

theorem kiShcr_honestAns_to_nativeAnsA {w : Nat} (hw0 : 0 < w) :
    letI := (kiPrWS w hw0).domCodec
    letI := (kiPrWS w hw0).pairCodec
    ∀ (g : AuthPTag) (x : (pqAuthPrimIface.dom g).denote)
      (a' : primSpec.Range ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩)),
      KiPrimInlTag tightWidths g →
      PrimAnsHonest ((kiPrWS w hw0).wireIso.toQ ⟨g, x⟩) a' →
      pqAuthPrimAnsBridge.nativeAnsA keyIndAnsCap g x ((kiPrWS w hw0).wireIso.ansBack ⟨g, x⟩ a') := by
  let _ := (kiPrWS w hw0).domCodec
  let _ := (kiPrWS w hw0).pairCodec
  intro g x a' hg hH
  refine kiShcr_shortAns_to_nativeAnsA hw0 g x _ hg ?_
  have h0 := primAnsHonest_shortAnsAt _ a' hH
  change (MainSecurity.BitCodec.encode (⟨(kiPrWS w hw0).toQ g x,
    (kiPrWS w hw0).ansFwd g x ((kiPrWS w hw0).ansBack g x a')⟩ :
      Σ q : primSpec.Domain, primSpec.Range q)).length ≤ _
  rwa [(kiPrWS w hw0).fwd_back g x a']

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonKiShcrLeaves
