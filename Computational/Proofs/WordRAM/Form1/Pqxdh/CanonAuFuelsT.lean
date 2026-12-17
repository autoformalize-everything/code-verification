/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile
import ProofLib.Solvers

/-!
# Scoped Truncating `Auth.{sig, gdh}` Reductions & Static Fuels (`CanonAuFuelsT`)

Untrusted, proofs only (`Computational/Proofs/`). Routes `Auth.sig` (`a1s2KindProgH`) and
`Auth.gdh` (`a1g2KindProgH`) through 32-byte-guarded `canonAuTruncR` (`canonAuTSigR`,
`canonAuTGdhR`), exports `authPqMFRedsTOf` / `authPqMFRedsT`, structural query/op/stat/cost
bounds, honest `RunEqD` transfer (`runEqD_wire_trunc1`, `authSigAdv_eq_of_canonKernelSimT`),
and static fuel obligations (`au_sig_fuels_okT`).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec OracleRAMTransducer RAMKindBudget RAMMacros RAMWordWindow
  wordsFor)
open _root_.ReductionDsl (AtomicPureOp Comp CostedReduction Env Expr GameCodec Iface Ty
  atomicPureOps bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (AuthAdversary BoundedAdv Bytes CryptoWellFormedPrimitivesδ GapSigEufCma
  Primitives QueryBudget Setup authSpec primImpl sigAndDdhSpec PrimBaseSpec)
open _root_.SignalPqxdh.Costed (AuthPTag PB pqAuthSigAndDdhIface sigAndDdhOracle)
open _root_.SignalPqxdh.Security (authGdhQueryBudget authKindCounts gdhPrimQueryBudget
  stepCostBudgetRAM stepCostBudgetSplitRAM)
open _root_.SignalPqxdh.Security.RAM (authGame authWireMin sigWire)
open Computational.Proofs.SignalPqxdh.Delta.KindSplit.Auth1KeyKindBundle (auth1KeyKindDslFamily)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthGapDhKH
  (a1g2KindProgH a1s2KindProgH)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndPrimElim
  (primBaseImpl_inr)
open Computational.Proofs.WordRAM.Compile.CodeSize (compNodes exprNodes)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (compOpsB exprOpsB redOpsB)
open Computational.Proofs.WordRAM.Compile.CompileRed (RedCode)
open Computational.Proofs.WordRAM.Compile.CompileSim (compileRedB)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.GuardInv (AnswersInSInv)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred wireBridge)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF pqAuthExtraOpB pqAuthMFOpB)
open Computational.Proofs.WordRAM.Compile.PqMFTightAuth (canonAuthSigDdhC_stats
  compNodes_mapQueryComp_add compQueries_mapQueryComp compSamps_mapQueryComp pqAuthTightCompLen
  pqAuthTightCompLen_mapQueryComp_add pqAuthTightExprLen pqAuthTightOpLen size_mapQueryComp_add)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn cost_reSampC reSampC reSampI reSampR)
open Computational.Proofs.WordRAM.Compile.ReSampDist (CoinUnif liftImpl)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqPhaseCodec (layW_authQ layW_bool layW_pb layW_pbPair
  natRC)
open Computational.Proofs.WordRAM.Native.PqPhaseLaySer (authQLay authRSer boolLay pbPairLay
  pbPairSer pbPqLay pbSer unitSer)
open Computational.Proofs.WordRAM.Form1.AdvTransfer (ImplClass RunEqD capChalS gdhReal sigReal)
open Computational.Proofs.WordRAM.Form1.KindFuel (withKindFuels)
open Computational.Proofs.WordRAM.Form1.PqAuthAnsBg (authSigDdhBg capDefault)
open Computational.Proofs.WordRAM.Form1.PqTagCapAuth (a1s2H_totalCost_le_RAM)
open Computational.Proofs.WordRAM.Form1.QueryCapTransferPrimS (coinUnif_capChalS_primL)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Assembly (AuthReds)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (AuthSigDdhTagInRange CanonAuthSigDdhTag
  CanonWidths canonAuthSigDdhQuery mapQueryComp mapQueryComp_compOpsB mapQueryComp_queriesIn
  mapQueryRed pqAuthSigDdhW_bridgeCompat pqAuthSigDdhWireSecW tightWidths)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonCompInst (a1s2H_inRange)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiCompInst (ansDeclOn_capChalS
  ansDeclOn_gdhReal ansDeclOn_sigReal)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonKiTrunc (AnsDeclOn EqOnInv InvPres KiTruncTag
  canonKiTruncC canonKiTruncC_opsB canonKiTruncC_queriesIn canonKiTruncQuery
  cost_canonKiTruncQuery_ki pureEval?_canonKiTruncQuery reSampC_canonKiTruncQuery_eqOnInv
  reSampR_mapQueryRed_eqOnInv truncQ)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonTruncE (truncE)
open Computational.Proofs.WordRAM.Form1.Pqxdh.Desc (compQueries compSamps isPqMFTbl0Op)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KernelSimCompile (AuthSigDdhDomShort CanonDom1
  auBg1 authAns_sigReal authAns_sig_adv_eq runEqD_wire_of_kernelSim1_q sigCap_coin_false')
open Computational.Proofs.WordRAM.Form1.Pqxdh.Link (KernelSim1 coinUnif_sigReal pqBaseSampFn
  pqBaseSampFn_deq runEqD_reSampR)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonClampIn (clampIn1 clampTypeCost
  cost_clampPhase1_le redQueriesIn_clampIn1)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonFuels (ArmSplit1OK AuthSplitNums
  a1s2H_handleCost_le_RAM authNIO_ge_n canonAuSigDdhC_cost_le canonAuthNatFuels
  mapQueryComp_cost_le_mul natRC_all_fuels_ok_offOn stepCostBudgetRAM_floor totalCost1_sum_le)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonMFOps (canonAuthSigDdhC_pqAuthMFOpB)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonRes (authPqMFReds dummyOracleRAMTransducer
  pqCanonTSplit pqCanonTUnif)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles (AuthNatFuels auBg1_le_auPTagCapG
  authAnsCap authPqMFRedsOf spqrOutBounded2_2pow17_of_linear)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auAuthSigDdhCapG nativeAnsAG
  pqECNatAuthSigDdhCapG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (SigInHonest
  SpqrOutBoundedLinear UnboundedAuthSide authNIO)

/-! ## §1. Scoped 32B-Guarded `canonAuTruncR` & Honest `EqOnInv`/`RunEqD` Agreement -/

/-- Option A 32-byte input-length-guarded `Auth.{sig, gdh}` query normalizer over
`pqAuthSigAndDdhIface`: guards `.isCanonical` (`|pk| = 32`) and `.ddh` slots 1 & 2
(`|X| = 32 ∧ |Y| = 32`), delegating all other tags to `canonKiTruncQuery`. -/
@[expose] def canonAuTruncQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} :
    (g : pqAuthSigAndDdhIface.Tag) → Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g) →
      Comp pqAtomicOps pqAuthSigAndDdhIface Γ (pqAuthSigAndDdhIface.cod g)
  | .inl (.inl .isCanonical), e =>
      .bind (.ret e)
        (.bind (.ret (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) .v0) (.nat 32)))
          (.bind (.query (I := pqAuthSigAndDdhIface) (Sum.inl (Sum.inl .isCanonical))
              (.ite .v0 .v1 (.op (O := pqAtomicOps) (.pbytesLit 32 []) .unit)))
            (.ret (.and .v1 .v0))))
  | .inr (.inr ()), e =>
      let z0 : Expr pqAtomicOps
        (.bool :: pqAuthSigAndDdhIface.dom (.inr (.inr ())) :: Γ) (PB 32) :=
        .op (O := pqAtomicOps) (.pbytesLit 32 []) .unit
      .bind (.ret e)
        (.bind (.ret (.and
            (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst .v0)) (.nat 32))
            (.eqN (.op (O := pqAtomicOps) (.pbytesLen 32) (.fst (.snd .v0))) (.nat 32))))
          (.bind (.query (I := pqAuthSigAndDdhIface) (Sum.inr (Sum.inr ()))
              (.ite .v0 .v1 (.pair z0 (.pair z0 (.snd (.snd .v1))))))
            (.ret (.and .v1 .v0))))
  | g, e => canonKiTruncQuery W g e

@[expose] def canonAuTruncC (W : CanonWidths) {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t :=
  mapQueryComp (fun g e => canonAuTruncQuery W g e) c

@[expose] def canonAuTruncR {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out :=
  mapQueryRed (fun g e => canonAuTruncQuery W g e) R

/-- `Auth.sig` reduction wrapped with `canonAuTruncR`. -/
@[expose] def canonAuTSigR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))

/-- `Auth.gdh` reduction wrapped with `canonAuTruncR`. -/
@[expose] def canonAuTGdhR (S : Setup) (b : QueryBudget) (w : ℕ) (hw : 0 < w) :=
  reSampR (pqBaseSampFn w hw) (canonAuTruncR tightWidths (clampIn1 (a1g2KindProgH S b)))

/-- Length-rejection invariant on `PrimBaseSpec + sigAndDdhSpec` challengers for
`canonAuTruncQuery`. -/
@[expose] def AuSigDdhLenGuardOn {σ : Type}
    (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (Inv : σ → Prop) : Prop :=
  (∀ (pk : Bytes) (s : σ), Inv s → pk.length ≠ 32 →
    (impl (.inl (.inr (.isCanonical pk)))).run s =
      ((impl (.inl (.inr (.isCanonical [])))).run s >>= fun p => pure (false, p.2))) ∧
  (∀ (X Y Z : Bytes) (s : σ), Inv s → (X.length == 32 && Y.length == 32) = false →
    (impl (.inr (.inr (X, Y, Z)))).run s =
      ((impl (.inr (.inr ([], [], Z)))).run s >>= fun p => pure (false, p.2)))

/-- Challenger implementations satisfying `InvPres`, `AnsDeclOn`, and `AuSigDdhLenGuardOn`. -/
@[expose] def AuDeclGood : ImplClass (PrimBaseSpec + sigAndDdhSpec) := fun _ impl s =>
  ∃ Inv, InvPres impl Inv ∧ AnsDeclOn impl Inv ∧ AuSigDdhLenGuardOn impl Inv ∧ Inv s

private theorem reSampC_canonAuTruncQuery_eqOnInv {σ : Type}
    {impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp)} {Inv : σ → Prop}
    (W : CanonWidths) (f : SampFn pqAuthSigAndDdhIface)
    (hA : AnsDeclOn impl Inv) (hL : AuSigDdhLenGuardOn impl Inv)
    {Γ : List (Ty pqAtomicSig)} (g : pqAuthSigAndDdhIface.Tag)
    (hg : AuthSigDdhTagInRange W g) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) :
    EqOnInv impl Inv ((reSampC f (canonAuTruncQuery W g e)).eval ρ)
      ((reSampC f (Comp.query g e)).eval ρ) := by
  have hsim : ∀ i : (PrimBaseSpec + sigAndDdhSpec).Domain,
      simulateQ impl (liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i)) =
        impl i := fun i => by rw [simulateQ_query]; simp
  rcases g with (t | t) | (m | u)
  · cases t with
    | isCanonical =>
      intro s hs
      let x : Bytes := e.eval ρ; let ok : Bool := decide (x.length = 32)
      let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inl (.inr (.isCanonical (if ok then x else [])))
      let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inl (.inr (.isCanonical x))
      change (simulateQ impl (((id : Bool → Bool) <$>
          liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i1)) >>=
          fun y => pure (ok && y))).run s =
        (simulateQ impl ((id : Bool → Bool) <$>
          liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i2))).run s
      rw [id_map, id_map, simulateQ_bind, hsim, hsim]
      simp only [StateT.run_bind, simulateQ_pure, StateT.run_pure]
      change (impl (.inl (.inr (.isCanonical (if decide ((e.eval ρ : Bytes).length = 32) = true
          then (e.eval ρ : Bytes) else []))))).run s >>=
          (fun p : Bool × σ => pure (decide ((e.eval ρ : Bytes).length = 32) && p.1, p.2)) =
        (impl (.inl (.inr (.isCanonical (e.eval ρ))))).run s
      cases hok : decide ((e.eval ρ : Bytes).length = 32)
      · dsimp only; simp only [Bool.false_and]
        exact (hL.1 (e.eval ρ) s hs (of_decide_eq_false hok)).symm
      · dsimp only; simp
    | _ => exact reSampC_canonKiTruncQuery_eqOnInv W f hA _ hg e ρ
  · exact reSampC_canonKiTruncQuery_eqOnInv W f hA _ hg e ρ
  · exact reSampC_canonKiTruncQuery_eqOnInv W f hA _ hg e ρ
  · cases u
    intro s hs
    let t : Bytes × Bytes × Bytes := e.eval ρ
    let ok : Bool := decide (t.1.length = 32) && decide (t.2.1.length = 32)
    let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inr (.inr (if ok then t else ([], [], t.2.2)))
    let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inr (.inr t)
    change (simulateQ impl (((id : Bool → Bool) <$>
        liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i1)) >>=
        fun y => pure (ok && y))).run s =
      (simulateQ impl ((id : Bool → Bool) <$>
        liftM (OracleSpec.query (spec := PrimBaseSpec + sigAndDdhSpec) i2))).run s
    rw [id_map, id_map, simulateQ_bind, hsim, hsim]
    simp only [StateT.run_bind, simulateQ_pure, StateT.run_pure]
    change (impl (.inr (.inr (if (decide (t.1.length = 32) && decide (t.2.1.length = 32)) = true
        then t else ([], [], t.2.2))))).run s >>=
        (fun p : Bool × σ => pure ((decide (t.1.length = 32) && decide (t.2.1.length = 32)) && p.1, p.2)) =
      (impl (.inr (.inr t))).run s
    rcases t with ⟨X, Y, Z⟩; dsimp only
    have hbeq : (decide (X.length = 32) && decide (Y.length = 32)) =
        (X.length == 32 && Y.length == 32) := by simp
    rw [hbeq]
    cases hxy : (X.length == 32 && Y.length == 32)
    · simp only [Bool.false_and]
      exact (hL.2 X Y Z s hs hxy).symm
    · simp

private theorem reSampR_canonAuTruncR_runEqD {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (f : SampFn pqAuthSigAndDdhIface)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out)
    (hR : RedQueriesIn (AuthSigDdhTagInRange W) R)
    (Adv : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote)
    {Good : ImplClass (PrimBaseSpec + sigAndDdhSpec)}
    (hG : ∀ σ impl s, Good σ impl s → AuDeclGood σ impl s) :
    RunEqD Good ((reSampR f (canonAuTruncR W R)).eval Adv x) ((reSampR f R).eval Adv x) := by
  intro σ impl s hg
  obtain ⟨Inv, hP, hA, hL, hs⟩ := hG σ impl s hg
  have hEq : (simulateQ impl ((reSampR f (canonAuTruncR W R)).eval Adv x)).run s =
      (simulateQ impl ((reSampR f R).eval Adv x)).run s :=
    reSampR_mapQueryRed_eqOnInv f (fun g e => canonAuTruncQuery W g e) hP
      (fun g hg e ρ => reSampC_canonAuTruncQuery_eqOnInv W f hA hL g hg e ρ) R hR Adv x s hs
  rw [hEq]

private theorem isCanonical_eq_false_of_len_ne {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {pk : Bytes} (h : pk.length ≠ 32) :
    P.isCanonical pk = false := by
  rw [hP.isCanonical_eq_isCanonicalRef]
  unfold _root_.SignalPqxdh.isCanonicalRef
  have hb : (pk.length == 32) = false := beq_false_of_ne h
  simp [hb]

private theorem isValidDhTriple_eq_false_of_not_len32 {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) {X Y Z : Bytes}
    (h : (X.length == 32 && Y.length == 32) = false) :
    P.isValidDhTriple X Y Z = false := by
  have hNotOn : ∀ pk : Bytes, pk.length ≠ 32 → ¬ _root_.SignalPqxdh.onCurveKey P pk := by
    rintro pk hne (hc | ⟨e, _, hpow⟩)
    · rw [isCanonical_eq_false_of_len_ne hP hne] at hc; cases hc
    · exact hne (hP.pow8_base_len pk e hpow)
  by_cases ht : P.isValidDhTriple X Y Z = true
  · exfalso
    obtain ⟨hX, hY, _⟩ := (hP.isValidDhTriple_eq_ref X Y Z).mp ht
    cases hX32 : (X.length == 32)
    · exact hX.elim (hNotOn X (beq_eq_false_iff_ne.mp hX32))
        (fun ⟨hL, _⟩ => beq_eq_false_iff_ne.mp hX32 hL)
    · cases hY32 : (Y.length == 32)
      · exact hY.elim (hNotOn Y (beq_eq_false_iff_ne.mp hY32))
          (fun ⟨hL, _⟩ => beq_eq_false_iff_ne.mp hY32 hL)
      · rw [hX32, hY32] at h; cases h
  · exact Bool.eq_false_iff.mpr ht

private theorem auSigDdhLenGuardOn_of_pure {σ : Type} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P)
    (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (hCan : ∀ pk s, (impl (.inl (.inr (.isCanonical pk)))).run s = pure (P.isCanonical pk, s))
    (hDdh : ∀ X Y Z s, (impl (.inr (.inr (X, Y, Z)))).run s = pure (P.isValidDhTriple X Y Z, s)) :
    AuSigDdhLenGuardOn impl (fun _ => True) := by
  refine ⟨fun pk s _ hlen => ?_, fun X Y Z s _ hlen => ?_⟩
  · rw [hCan pk s, hCan [] s, isCanonical_eq_false_of_len_ne hP hlen]; simp
  · rw [hDdh X Y Z s, hDdh [] [] Z s, isValidDhTriple_eq_false_of_not_len32 hP hlen]; simp

private theorem auSigDdhLenGuardOn_capChalS {k : ℕ}
    (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hpsCan : ∀ j pk, ps j (.inl (.inr (.isCanonical pk))) = ps j (.inl (.inr (.isCanonical []))))
    (hpsDdh : ∀ j X Y Z, ps j (.inr (.inr (X, Y, Z))) = ps j (.inr (.inr ([], [], Z))))
    {σ : Type} (impl : QueryImpl (PrimBaseSpec + sigAndDdhSpec) (StateT σ ProbComp))
    (Inv : σ → Prop) (hL : AuSigDdhLenGuardOn impl Inv) :
    AuSigDdhLenGuardOn (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec)) impl)
      (fun bs => Inv bs.2) := by
  refine ⟨fun pk bs hs hlen => ?_, fun X Y Z bs hs hlen => ?_⟩
  · let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inl (.inr (.isCanonical pk))
    let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inl (.inr (.isCanonical []))
    have hblk : (∃ j, ps j i1 = true ∧ bs.1 j = 0) ↔ (∃ j, ps j i2 = true ∧ bs.1 j = 0) := by
      simp only [i1, i2, hpsCan]
    have hdec : _root_.MainSecurity.capDec ps i1 bs.1 = _root_.MainSecurity.capDec ps i2 bs.1 := by
      funext j; simp only [_root_.MainSecurity.capDec, i1, i2, hpsCan]
    change (if ∃ j, ps j i1 = true ∧ bs.1 j = 0 then
        pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i1, bs)
      else (fun p => (p.1, (_root_.MainSecurity.capDec ps i1 bs.1, p.2))) <$> (impl i1).run bs.2) =
      ((if ∃ j, ps j i2 = true ∧ bs.1 j = 0 then
          pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i2, bs)
        else (fun p => (p.1, (_root_.MainSecurity.capDec ps i2 bs.1, p.2))) <$> (impl i2).run bs.2) >>=
          fun p => pure (false, p.2))
    by_cases hb : ∃ j, ps j i2 = true ∧ bs.1 j = 0
    · simp only [hblk.mpr hb, hb, ↓reduceIte, pure_bind]; rfl
    · simp only [show ¬ (∃ j, ps j i1 = true ∧ bs.1 j = 0) from fun h => hb (hblk.mp h), hb,
        ↓reduceIte, hdec]
      rw [hL.1 pk bs.2 hs hlen]
      simp [i2, map_eq_bind_pure_comp, bind_assoc]
  · let i1 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inr (.inr (X, Y, Z))
    let i2 : (PrimBaseSpec + sigAndDdhSpec).Domain := .inr (.inr ([], [], Z))
    have hblk : (∃ j, ps j i1 = true ∧ bs.1 j = 0) ↔ (∃ j, ps j i2 = true ∧ bs.1 j = 0) := by
      simp only [i1, i2, hpsDdh]
    have hdec : _root_.MainSecurity.capDec ps i1 bs.1 = _root_.MainSecurity.capDec ps i2 bs.1 := by
      funext j; simp only [_root_.MainSecurity.capDec, i1, i2, hpsDdh]
    change (if ∃ j, ps j i1 = true ∧ bs.1 j = 0 then
        pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i1, bs)
      else (fun p => (p.1, (_root_.MainSecurity.capDec ps i1 bs.1, p.2))) <$> (impl i1).run bs.2) =
      ((if ∃ j, ps j i2 = true ∧ bs.1 j = 0 then
          pure (capDefault (PrimBaseSpec + sigAndDdhSpec) i2, bs)
        else (fun p => (p.1, (_root_.MainSecurity.capDec ps i2 bs.1, p.2))) <$> (impl i2).run bs.2) >>=
          fun p => pure (false, p.2))
    by_cases hb : ∃ j, ps j i2 = true ∧ bs.1 j = 0
    · simp only [hblk.mpr hb, hb, ↓reduceIte, pure_bind]; rfl
    · simp only [show ¬ (∃ j, ps j i1 = true ∧ bs.1 j = 0) from fun h => hb (hblk.mp h), hb,
        ↓reduceIte, hdec]
      rw [hL.2 X Y Z bs.2 hs hlen]
      simp [i2, map_eq_bind_pure_comp, bind_assoc]

private theorem auDeclGood_capChalS_sigReal {k : ℕ} {P : Primitives}
    (hP : CryptoWellFormedPrimitivesδ P) (sk : Bytes)
    (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hpsCan : ∀ j pk, ps j (.inl (.inr (.isCanonical pk))) = ps j (.inl (.inr (.isCanonical []))))
    (hpsDdh : ∀ j X Y Z, ps j (.inr (.inr (X, Y, Z))) = ps j (.inr (.inr ([], [], Z))))
    (bs : (Fin k → ℕ) × List Bytes) :
    AuDeclGood _ (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (sigReal P P.isValidDhTriple sk)) bs :=
  ⟨fun _ => True, fun _ _ _ _ _ => trivial,
    ansDeclOn_capChalS ps _ (fun _ => True) (ansDeclOn_sigReal hP P.isValidDhTriple sk),
    auSigDdhLenGuardOn_capChalS ps hpsCan hpsDdh _ (fun _ => True)
      (auSigDdhLenGuardOn_of_pure hP _
        (fun pk s => by change (StateT.lift (primImpl P (.isCanonical pk))).run s = _
                        simp [primImpl, StateT.run_lift])
        (fun _ _ _ _ => rfl)),
    trivial⟩

/-- `AuDeclGood` at `capChalS ps (capDefault ...) (liftImpl (gdhReal P P.isValidDhTriple sc))`. -/
theorem auDeclGood_capChalS_gdhReal {k : ℕ} {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (sc : Bytes) (ps : Fin k → (PrimBaseSpec + sigAndDdhSpec).Domain → Bool)
    (hpsCan : ∀ j pk, ps j (.inl (.inr (.isCanonical pk))) = ps j (.inl (.inr (.isCanonical []))))
    (hpsDdh : ∀ j X Y Z, ps j (.inr (.inr (X, Y, Z))) = ps j (.inr (.inr ([], [], Z))))
    (bs : (Fin k → ℕ) × Unit) :
    AuDeclGood _ (capChalS ps (capDefault (PrimBaseSpec + sigAndDdhSpec))
      (liftImpl (gdhReal P P.isValidDhTriple sc))) bs :=
  ⟨fun _ => True, fun _ _ _ _ _ => trivial,
    ansDeclOn_capChalS ps _ (fun _ => True) (ansDeclOn_gdhReal hP P.isValidDhTriple sc),
    auSigDdhLenGuardOn_capChalS ps hpsCan hpsDdh _ (fun _ => True)
      (auSigDdhLenGuardOn_of_pure hP _
        (fun pk s => by dsimp only [liftImpl, gdhReal]
                        rw [StateT.run_lift, QueryImpl.add_apply_inl, primBaseImpl_inr]; rfl)
        (fun X Y Z s => by dsimp only [liftImpl, gdhReal]; rw [StateT.run_lift]; simp)),
    trivial⟩

/-! ## §2. Native `RedCode`s, `authPqMFRedsTOf` / `authPqMFRedsT`, & Structural Bounds -/

/-- Native `RedCode` for `canonAuTSigR` over `(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw authAnsCap)`. -/
@[expose] def canonAuTSigNatRCG (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTSigR S b w (by omega))
    FB HB F.sigXI F.sigXS F.sigXF F.sigTDI F.sigTSI F.sigTDS F.sigTSS F.sigTDF F.sigTSF
    (pbPqLay 32) (layW_pb (by omega) 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbPairSer w 1569 64 []) 3

/-- Native `RedCode` for `canonAuTGdhR` over `(pqAuthEMF w, pqECNatAuthSigDdhCapG w hw authAnsCap)`. -/
@[expose] def canonAuTGdhNatRCG (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : RedCode :=
  let FB := wordsFor w (authNIO n) + 2
  let HB := FB + 3 + 2000000
  natRC (by omega) (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
    (canonAuTGdhR S b w (by omega))
    FB HB F.gdhXI F.gdhXS F.gdhXF F.gdhTDI F.gdhTSI F.gdhTDS F.gdhTSS F.gdhTDF F.gdhTSF
    (pbPairLay 32 32) (layW_pbPair (by omega) 32 32) (unitSer w [])
    authQLay (layW_authQ hw) (authRSer w [])
    boolLay (layW_bool w) (pbSer w 32 []) 3

/-- Truncating canonical hoisted macro-free `AuthReds` (`pqAuthEMF w`, `Bm = 35`). -/
@[expose] def authPqMFRedsTOf (S : Setup) (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w)
    (n : ℕ) (F : AuthNatFuels) : AuthReds :=
  { (authPqMFRedsOf S b hw n F) with
    sig := withKindFuels
      (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
        (canonAuTSigR S b w (by omega)) (canonAuTSigNatRCG S b hw n F))
      F.sigKs
    gdh := withKindFuels
      (compileRedB 35 w (pqAuthEMF w) (pqECNatAuthSigDdhCapG w (by omega) authAnsCap)
        (canonAuTGdhR S b w (by omega)) (canonAuTGdhNatRCG S b hw n F))
      F.gdhKs }

/-- Total `(b, w, n)` truncating canonical hoisted macro-free `AuthReds` family. -/
@[expose] def authPqMFRedsT (S : Setup) (F : QueryBudget → ℕ → ℕ → AuthNatFuels)
    (b : QueryBudget) (w n : ℕ) : AuthReds :=
  if hw : 64 ≤ w then
    authPqMFRedsTOf S b hw n (F b w n)
  else
    { (authPqMFReds S F b w n) with
      sig := dummyOracleRAMTransducer
      gdh := dummyOracleRAMTransducer }

theorem authPqMFRedsT_of_ge64 (S : Setup) (F : QueryBudget → ℕ → ℕ → AuthNatFuels)
    (b : QueryBudget) {w : ℕ} (hw : 64 ≤ w) (n : ℕ) :
    authPqMFRedsT S F b w n = authPqMFRedsTOf S b hw n (F b w n) := by
  simp [authPqMFRedsT, hw]

private theorem canonAuTruncC_queriesIn (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    QueriesIn (CanonAuthSigDdhTag W) (canonAuTruncC W c) :=
  mapQueryComp_queriesIn _ (fun g e => by
    rcases g with (t0 | t0) | (m | u)
    · cases t0 with
      | isCanonical => exact ⟨trivial, trivial, trivial, trivial⟩
      | _ => exact canonKiTruncC_queriesIn W (Comp.query _ e)
    · exact canonKiTruncC_queriesIn W (Comp.query _ e)
    · exact canonKiTruncC_queriesIn W (Comp.query _ e)
    · cases u; exact ⟨trivial, trivial, trivial, trivial⟩) c

theorem canonAuTruncR_queriesIn {κ : Type} {G : OracleSpec κ} {Cd : GameCodec pqAtomicSig G}
    {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    RedQueriesIn (CanonAuthSigDdhTag W) (canonAuTruncR W R) :=
  ⟨canonAuTruncC_queriesIn W R.init, canonAuTruncC_queriesIn W R.handle,
    canonAuTruncC_queriesIn W R.finish⟩

private theorem canonAuTruncC_pqAuthMFOpB (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compOpsB pqAuthMFOpB (canonAuTruncC W c) = compOpsB pqAuthMFOpB c :=
  have hKi : ∀ {Δ u} (d : Comp pqAtomicOps pqAuthSigAndDdhIface Δ u),
      compOpsB pqAuthMFOpB (canonKiTruncC W d) = compOpsB pqAuthMFOpB d :=
    canonKiTruncC_opsB W pqAuthMFOpB (fun _ => rfl)
      (fun g e => canonAuthSigDdhC_pqAuthMFOpB W (Comp.query g e))
  mapQueryComp_compOpsB (p := pqAuthMFOpB) _ (fun g e => by
    have hpLen : pqAuthMFOpB (.pbytesLen 32) = true := rfl
    have hpLit : pqAuthMFOpB (.pbytesLit 32 []) = true := rfl
    rcases g with (t0 | t0) | (m | u)
    · cases t0 with
      | isCanonical =>
        simp [canonAuTruncQuery, compOpsB, exprOpsB, Expr.v0, Expr.v1, hpLen, hpLit]
      | _ => exact hKi (Comp.query _ e)
    · exact hKi (Comp.query _ e)
    · exact hKi (Comp.query _ e)
    · cases u
      simp [canonAuTruncQuery, compOpsB, exprOpsB, Expr.v0, Expr.v1, hpLen, hpLit]) c

theorem redOpsB_canonAuTruncR_pqAuthMFOpB {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec pqAtomicSig G} {rIn aIn aOut out : Ty pqAtomicSig} (W : CanonWidths)
    (R : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn aIn aOut out) :
    redOpsB pqAuthMFOpB (canonAuTruncR W R) = redOpsB pqAuthMFOpB R := by
  show (compOpsB pqAuthMFOpB (canonAuTruncC W R.init) &&
      (compOpsB pqAuthMFOpB (canonAuTruncC W R.handle) &&
        compOpsB pqAuthMFOpB (canonAuTruncC W R.finish))) = _
  simp [redOpsB, canonAuTruncC_pqAuthMFOpB]

private theorem truncE_ki_bounds (g : pqAuthSigAndDdhIface.Tag) (hg : KiTruncTag g)
    {Γ : List (Ty pqAtomicSig)} :
    let te : Expr pqAtomicOps (pqAuthSigAndDdhIface.cod g :: Γ) _ :=
      truncE (pqAuthSigAndDdhIface.cod g) (.var .zero)
    te.size ≤ 13 ∧ exprNodes te ≤ 13 ∧ pqAuthTightExprLen te ≤ 394 := by
  rcases g with (t | t) | (m | u)
  · cases t <;>
      refine ⟨by simp [truncE, Expr.size, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize],
        by simp [truncE, exprNodes],
        by simp [truncE, pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, pqAuthExtraOpB]⟩
  · exact hg.elim
  · refine ⟨by simp [truncE, Expr.size, pqAtomicOps, atomicPureOps, AtomicPureOp.opSize,
        sigAndDdhOracle],
      by simp [truncE, exprNodes, sigAndDdhOracle],
      by simp [truncE, pqAuthTightExprLen, pqAuthTightOpLen, isPqMFTbl0Op, pqAuthExtraOpB,
        sigAndDdhOracle]⟩
  · exact hg.elim

/-- Unified additive size/node/length bounds across `canonAuTruncC W c` over `pqAuthEMF`. -/
theorem canonKiTruncC_auth_stats (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    {t : Ty pqAtomicSig} (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t) :
    compSamps (canonAuTruncC W c) = compSamps c ∧
      compQueries (canonAuTruncC W c) = compQueries c ∧
      (canonAuTruncC W c).size ≤ c.size + 45 * compQueries c ∧
      compNodes (canonAuTruncC W c) ≤ compNodes c + 40 * compQueries c ∧
      pqAuthTightCompLen (canonAuTruncC W c) ≤ pqAuthTightCompLen c + 900 * compQueries c := by
  have hb32 : bits 32 = 6 := by decide
  have hopL1 : pqAuthTightOpLen (.pbytesLen 32) = 48 := rfl
  have hopL2 : pqAuthTightOpLen (.pbytesLit 32 []) = 98 := rfl
  have hQKi : ∀ {Δ} (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Δ _),
      compSamps (canonKiTruncQuery W g e) = 0 ∧ compQueries (canonKiTruncQuery W g e) = 1 ∧
      (canonKiTruncQuery W g e).size ≤ e.size + 1 + 45 ∧
      compNodes (canonKiTruncQuery W g e) ≤ exprNodes e + 1 + 40 ∧
      pqAuthTightCompLen (canonKiTruncQuery W g e) ≤ pqAuthTightExprLen e + 1145 + 900 := by
    intro Δ g e
    obtain ⟨hs0, hq0, hsz0, hn0, hl0⟩ := canonAuthSigDdhC_stats W (Comp.query g e)
    simp only [Comp.size, compNodes, pqAuthTightCompLen, compSamps, compQueries, Nat.mul_one]
      at hs0 hq0 hsz0 hn0 hl0
    change compSamps (canonAuthSigDdhQuery W g e) = 0 at hs0
    change compQueries (canonAuthSigDdhQuery W g e) = 1 at hq0
    change (canonAuthSigDdhQuery W g e).size ≤ _ at hsz0
    change compNodes (canonAuthSigDdhQuery W g e) ≤ _ at hn0
    change pqAuthTightCompLen (canonAuthSigDdhQuery W g e) ≤ _ at hl0
    rcases g with (t0 | t0) | (m | u)
    · obtain ⟨hts, htn, htl⟩ := truncE_ki_bounds (.inl (.inl t0)) trivial (Γ := Δ)
      dsimp only [pqAuthSigAndDdhIface, _root_.SignalPqxdh.Costed.pqAuthChalIface] at hts htn htl
      refine ⟨by simp [canonKiTruncQuery, truncQ, compSamps, hs0],
        by simp [canonKiTruncQuery, truncQ, compQueries, hq0], ?_, ?_, ?_⟩ <;>
        (simp only [canonKiTruncQuery, truncQ, Comp.size, compNodes, pqAuthTightCompLen]
         bound_solve)
    · exact ⟨hs0, hq0, by dsimp only [canonKiTruncQuery]; bound_solve,
        by dsimp only [canonKiTruncQuery]; bound_solve,
        by dsimp only [canonKiTruncQuery]; bound_solve⟩
    · obtain ⟨hts, htn, htl⟩ := truncE_ki_bounds (.inr (.inl m)) trivial (Γ := Δ)
      dsimp only [pqAuthSigAndDdhIface, _root_.SignalPqxdh.Costed.pqAuthChalIface] at hts htn htl
      refine ⟨by simp [canonKiTruncQuery, truncQ, compSamps, hs0],
        by simp [canonKiTruncQuery, truncQ, compQueries, hq0], ?_, ?_, ?_⟩ <;>
        (simp only [canonKiTruncQuery, truncQ, Comp.size, compNodes, pqAuthTightCompLen]
         bound_solve)
    · exact ⟨hs0, hq0, by dsimp only [canonKiTruncQuery]; bound_solve,
        by dsimp only [canonKiTruncQuery]; bound_solve,
        by dsimp only [canonKiTruncQuery]; bound_solve⟩
  have hQ : ∀ {Δ} (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Δ _),
      compSamps (canonAuTruncQuery W g e) = 0 ∧ compQueries (canonAuTruncQuery W g e) = 1 ∧
      (canonAuTruncQuery W g e).size ≤ e.size + 1 + 45 ∧
      compNodes (canonAuTruncQuery W g e) ≤ exprNodes e + 1 + 40 ∧
      pqAuthTightCompLen (canonAuTruncQuery W g e) ≤ pqAuthTightExprLen e + 1145 + 900 := by
    intro Δ g e
    rcases g with (t0 | t0) | (m | u)
    · cases t0 with
      | isCanonical =>
        refine ⟨rfl, rfl, ?_, ?_, ?_⟩
        · dsimp only [canonAuTruncQuery, Comp.size, Expr.size, Expr.v0, Expr.v1,
            pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]
          rw [hb32]; simp only [List.length_nil]; bound_solve
        · dsimp only [canonAuTruncQuery, compNodes, exprNodes, Expr.v0, Expr.v1]; bound_solve
        · dsimp only [canonAuTruncQuery, pqAuthTightCompLen, pqAuthTightExprLen, Expr.v0, Expr.v1]
          rw [hopL1, hopL2]; bound_solve
      | _ => exact hQKi _ e
    · exact hQKi _ e
    · exact hQKi _ e
    · cases u
      refine ⟨rfl, rfl, ?_, ?_, ?_⟩
      · dsimp only [canonAuTruncQuery, Comp.size, Expr.size, Expr.v0, Expr.v1,
          pqAtomicOps, atomicPureOps, AtomicPureOp.opSize]
        rw [hb32]; simp only [List.length_nil]; bound_solve
      · dsimp only [canonAuTruncQuery, compNodes, exprNodes, Expr.v0, Expr.v1]; bound_solve
      · dsimp only [canonAuTruncQuery, pqAuthTightCompLen, pqAuthTightExprLen, Expr.v0, Expr.v1]
        rw [hopL1, hopL2]; bound_solve
  exact ⟨compSamps_mapQueryComp _ (fun g e => (hQ g e).1) c,
    compQueries_mapQueryComp _ (fun g e => (hQ g e).2.1) c,
    size_mapQueryComp_add _ (fun g e => (hQ g e).2.2.1) c,
    compNodes_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.1) c,
    pqAuthTightCompLen_mapQueryComp_add _ (fun g e => (hQ g e).2.2.2.2) c⟩

/-! ## §3. Honest `RunEqD` Transfer & `Auth.sig` Advantage Link -/

theorem runEqD_wire_trunc1 {ιG ιW : Type} {G : OracleSpec.{0, 0} ιG}
    {W : OracleSpec.{0, 0} ιW}
    [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    (B : Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso.WireSec W
      (PrimBaseSpec + sigAndDdhSpec) pqAuthSigAndDdhIface)
    {br : _root_.MainSecurity.TargetWireBridge W (PrimBaseSpec + sigAndDdhSpec)}
    (hB : Computational.Proofs.WordRAM.Form1.Pqxdh.Link.WireCompat B br)
    (f : SampFn pqAuthSigAndDdhIface)
    (hf : ∀ s x, f s x =ᵈ pqAuthSigAndDdhIface.smp.samp s x)
    (Ans : AnsPred pqAuthSigAndDdhIface)
    (Q : ∀ g : pqAuthSigAndDdhIface.Tag, (pqAuthSigAndDdhIface.dom g).denote → Prop)
    {Cd : GameCodec pqAtomicSig G} {rIn out : Ty pqAtomicSig}
    (Rd0 : CostedReduction pqAtomicOps pqAuthSigAndDdhIface G Cd rIn .unit .bool out)
    (hQ0 : RedQueriesIn (AuthSigDdhTagInRange tightWidths) Rd0)
    (wire : _root_.MainSecurity.TransducerWireSpec G W (PrimBaseSpec + sigAndDdhSpec)
      rIn.denote Unit Bool out.denote)
    (hw_br : wire.bridge = br)
    (R : OracleRAMTransducer) (w qFuel : ℕ)
    (oa : OracleComp (unifSpec + G) Bool) (x : rIn.denote)
    (hSim : KernelSim1 B f Ans (canonAuTruncR tightWidths Rd0) wire R w qFuel oa x)
    (hQW : CanonDom1 f Ans Q (canonAuTruncR tightWidths Rd0) oa x) :
    RunEqD
      (fun σ chal s =>
        (CoinUnif (fun m => (reSampI pqAuthSigAndDdhIface f).fwdU m) chal ∧
          ∃ Inv, AnswersInSInv (chal ∘ₛ wireBridge (reSampI pqAuthSigAndDdhIface f))
            (fun g x' y => Q g x' → Ans g x' y) Inv ∧ Inv s) ∧
        AuDeclGood σ chal s)
      (R.eval w RAMMacros.none wire (fun _ => oa) x qFuel)
      (Rd0.eval (fun _ => oa) x) :=
  (runEqD_wire_of_kernelSim1_q B hB f Ans Q (canonAuTruncR tightWidths Rd0) wire hw_br
    R w qFuel oa x hSim hQW.out (fun _ _ _ hg => hg.1.2)).trans
    ((reSampR_canonAuTruncR_runEqD tightWidths f Rd0 hQ0 (fun _ => oa) x
      (fun _ _ _ hg => hg.2)).trans
      (runEqD_reSampR f hf Rd0 oa x (fun _ _ _ hg => hg.1.1)))

/-- Standalone T-arm `Auth.sig` advantage link (`canonAuTSigR` → `(auth1KeyKindDslFamily S).R.eval.sig`). -/
theorem authSigAdv_eq_of_canonKernelSimT {S : Setup} {b : QueryBudget} {w : ℕ}
    (hW : RAMWordWindow w) {Rsig : OracleRAMTransducer} {A : BoundedAdv (AuthAdversary S) b}
    (hSigK : ∀ pk : Bytes, SigInHonest pk →
      KernelSim1 (pqAuthSigDdhWireSecW tightWidths) (pqBaseSampFn w (by have := hW.1; omega))
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b)))
        (sigWire (authGame S)) Rsig w b.q_total A.1.run pk)
    (hSigD : ∀ pk : Bytes, SigInHonest pk →
      CanonDom1 (pqBaseSampFn w (by have := hW.1; omega))
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (canonAuTruncR tightWidths (clampIn1 (a1s2KindProgH S b))) A.1.run pk)
    {P : Primitives} (hP : CryptoWellFormedPrimitivesδ P)
    (hSpqr : SpqrOutBoundedLinear P) :
    GapSigEufCma P P.isValidDhTriple
        (_root_.SignalPqxdh.Security.RAM.sigAdvOf w Rsig (authGame S) A.1.run b.q_total
          (2 * min S.N_spk_tot S.N_recv) (authGdhQueryBudget S b) (gdhPrimQueryBudget S b)) =
      GapSigEufCma P P.isValidDhTriple ((auth1KeyKindDslFamily S).R.eval.sig b A) := by
  have hw0 : 0 < w := by have := hW.1; omega
  have hSigDdh : ∀ g x y,
      (@BitCodec.encode _ ((pqAuthSigAndDdhIface.cod g).wordCodec 1) y).length ≤
        (match g with | .inl t => auBg1 authAnsCap t | .inr c => authSigDdhBg 1 (2 ^ 17) (.inr c)) →
      nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap) g x y :=
    fun g _ y hy => le_trans
      (pqAuthSigDdhAnsBridge.layEnc_length_le_of_wordCodec_le Nat.one_pos g y hy)
      (by rcases g with t | (_ | ⟨⟩)
          · exact auBg1_le_auPTagCapG authAnsCap t
          · exact le_rfl
          · dsimp only [auAuthSigDdhCapG, authSigDdhBg]; decide)
  exact authAns_sig_adv_eq hP
    (fun pk hpkLen => PqCanonClampIn.clampIn1_eval _ _ (PqCanonClampIn.clampFixedBounded_sig hpkLen) ▸
      runEqD_wire_trunc1 (pqAuthSigDdhWireSecW tightWidths)
        (pqAuthSigDdhW_bridgeCompat tightWidths) (pqBaseSampFn w hw0) (pqBaseSampFn_deq w hw0)
        (nativeAnsAG pqAuthSigDdhAnsBridge (auAuthSigDdhCapG authAnsCap))
        (AuthSigDdhDomShort (2 ^ 17) (2 ^ 17) (2 ^ 17))
        (clampIn1 (a1s2KindProgH S b)) (redQueriesIn_clampIn1 _ _ (a1s2H_inRange S b))
        (sigWire (authGame S)) rfl Rsig w b.q_total A.1.run pk
        (hSigK pk hpkLen) (hSigD pk hpkLen))
    (fun sk => ⟨⟨coinUnif_capChalS_primL _ _ sigCap_coin_false' _
        (coinUnif_sigReal P P.isValidDhTriple sk),
      fun _ => True,
      authAns_sigReal hP (spqrOutBounded2_2pow17_of_linear hSpqr.1 hSpqr.2)
        P.isValidDhTriple sk (by decide) (by decide) (by decide) (by decide) hSigDdh _,
      trivial⟩,
      auDeclGood_capChalS_sigReal hP sk _ (fun j _ => by fin_cases j <;> rfl)
        (fun j _ _ _ => by fin_cases j <;> rfl) _⟩)

/-! ## §4. Dynamic Cost Bound & Static Fuel Obligations (`au_sig_fuels_okT`) -/

theorem pureEval?_canonAuTruncQuery (W : CanonWidths) {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g))
    (ρ : Env Γ) : (canonAuTruncQuery W g e).pureEval? ρ = none := by
  rcases g with (t | t) | (m | u)
  · cases t with
    | isCanonical => rfl
    | _ => exact pureEval?_canonKiTruncQuery W _ e ρ
  · exact pureEval?_canonKiTruncQuery W _ e ρ
  · exact pureEval?_canonKiTruncQuery W _ e ρ
  · cases u; rfl

private theorem cost_canonKiTruncQuery_au {Γ : List (Ty pqAtomicSig)}
    (g : pqAuthSigAndDdhIface.Tag) (hg : AuthSigDdhTagInRange tightWidths g)
    (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) :
    (canonAuTruncQuery tightWidths g e).cost ≤ 310 * (Comp.query g e).cost := by
  have hb32 : bits 32 = 6 := by decide
  have hcLen : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLen 32) ≤ 40 := by decide
  have hcLit : _root_.ReductionDsl.AtomicPureOp.cost 0 (.pbytesLit 32 []) ≤ 40 := by decide
  rcases g with (t | t) | (m | u)
  · have hki := (cost_canonKiTruncQuery_ki (.inl (.inl t)) hg e).trans
      (Nat.mul_le_mul_right _ (by decide : 58 ≤ 310))
    cases t with
    | isCanonical =>
      have hq1 : AuthPTag.qCost (.inl .isCanonical) = 33 := rfl
      dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
        pqAtomicOps, atomicPureOps]
      rw [hq1, hb32]; bound_solve
    | _ => exact hki
  · exact canonAuSigDdhC_cost_le (Comp.query (I := pqAuthSigAndDdhIface) (.inl (.inr t)) e) hg
  · exact (cost_canonKiTruncQuery_ki (.inr (.inl m)) hg e).trans
      (Nat.mul_le_mul_right _ (by decide : 58 ≤ 310))
  · cases u
    have hq2 : sigAndDdhOracle.qCost (.inr ()) = 97 := rfl
    dsimp only [canonAuTruncQuery, Comp.cost, Expr.cost, Expr.v0, Expr.v1,
      pqAtomicOps, atomicPureOps]
    rw [hq2, hb32]; bound_solve

/-- Worst-case `Comp.cost` bound `≤ 310 ×` for `canonAuTruncC` on `pqAuthSigAndDdhIface`. -/
theorem canonAuKiTruncC_cost_le {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqAuthSigAndDdhIface Γ t)
    (hc : QueriesIn (AuthSigDdhTagInRange tightWidths) c) :
    (canonAuTruncC tightWidths c).cost ≤ 310 * c.cost :=
  mapQueryComp_cost_le_mul (K := 310) (by decide)
    (fun g e => canonAuTruncQuery tightWidths g e)
    (fun g hg e => cost_canonKiTruncQuery_au g hg e) c hc

/-- Static fuel obligations (`tStep_le`, `total_le`, `kind_le`) for `authPqMFRedsTOf.sig`
(`canonAuTSigR`) at `canonAuthNatFuels` (`pqCanonKindListOffOn` on `sigKs`). -/
theorem au_sig_fuels_okT (S : Setup) (b : QueryBudget) {w n : ℕ} (hs : UnboundedAuthSide S b w n)
    (N : AuthSplitNums) (hSp : ArmSplit1OK (a1s2KindProgH S b) (authKindCounts b)
      (stepCostBudgetSplitRAM S b (b.q_ro + b.q_roRoot)) N.sig) :
    let R := (authPqMFRedsTOf S b hs.1.1 n (canonAuthNatFuels b n N)).sig
    R.tStep ≤ pqCanonTUnif S b (authNIO n) ∧
    R.tInit + b.q_total * R.tStep + R.tFin ≤ pqCanonTUnif S b (authNIO n) ∧
    RAMKindBudget R w n 2 (authKindCounts b)
      (pqCanonTSplit S b (b.q_ro + b.q_roRoot) (authNIO n)) := by
  let P0 := a1s2KindProgH S b
  have hT := a1s2H_inRange S b
  have hTc := redQueriesIn_clampIn1 _ _ hT
  have hFl := stepCostBudgetRAM_floor S b
  have hi0 := cost_clampPhase1_le P0.init
  have hct : clampTypeCost (_root_.ReductionDsl.PB 32) ≤ 10000 := by decide
  have hi := canonAuKiTruncC_cost_le _ hTc.init
  have hh := canonAuKiTruncC_cost_le _ hT.handle
  have hf := canonAuKiTruncC_cost_le _ hT.finish
  have hHdl0 := a1s2H_handleCost_le_RAM S b
  have hTot0 := a1s2H_totalCost_le_RAM S b
  have hs0 := totalCost1_sum_le P0 b.q_total
  have hFix0 := hSp.fix_le
  have hHdl : 35 * (canonAuTSigR S b w (by have := hs.1.1; omega)).handle.cost ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [canonAuTSigR, reSampR]; rw [cost_reSampC]
    exact (Nat.mul_le_mul_left 35 (hh.trans (Nat.mul_le_mul_left 310 hHdl0))).trans (by bound_solve)
  have hTot : 35 * ((canonAuTSigR S b w (by have := hs.1.1; omega)).init.cost +
      b.q_total * (canonAuTSigR S b w (by have := hs.1.1; omega)).handle.cost +
      (canonAuTSigR S b w (by have := hs.1.1; omega)).finish.cost) ≤
      12000 * stepCostBudgetRAM S b := by
    dsimp only [P0, canonAuTSigR, reSampR, canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1]
      at hi hh hf hi0 hs0 hTot0 ⊢
    rw [cost_reSampC, cost_reSampC, cost_reSampC]
    have hm := Nat.mul_le_mul_left b.q_total hh
    rw [Nat.mul_left_comm] at hm; omega
  have hFix : 35 * ((canonAuTSigR S b w (by have := hs.1.1; omega)).init.cost +
      (canonAuTSigR S b w (by have := hs.1.1; omega)).finish.cost) ≤
      10850 * N.sig.cFix + 200000000 := by
    dsimp only [P0, canonAuTSigR, reSampR, canonAuTruncR, mapQueryRed, canonAuTruncC, clampIn1]
      at hi hf hi0 hFix0 ⊢
    rw [cost_reSampC, cost_reSampC]; omega
  dsimp only [authPqMFRedsTOf, canonAuTSigNatRCG, canonAuthNatFuels]
  exact natRC_all_fuels_ok_offOn S b hs.1.1 (le_trans (by unfold authWireMin; decide) hs.2.1)
    (authNIO_ge_n n) (authKindCounts b) rfl rfl (Nat.min_le_right _ _) (Nat.min_le_right _ _)
    (by decide) (by decide) (by decide) (by decide) (Nat.le_add_right _ _)
    N.sig hHdl hTot hFix hSp.split_le

end Computational.Proofs.WordRAM.Form1.Pqxdh.CanonAuFuelsT
