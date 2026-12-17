/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsLiftCost  -- proof-setup: allow-public-import statements use FsAdv1Code/FsAdv2Code/fsCostedRedsInst
public import Computational.Proofs.WordRAM.Compile.ReSampDist  -- proof-setup: allow-public-import statements use reSampI/reSampR/reSampR2/DEqS
public import Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic  -- proof-setup: allow-public-import statements use atomicBaseRand/unifSampR

/-!
# Re-sampled (`reSampR`) Session FS compilation & cost/distribution transfers (`FsReSamp`)

Untrusted, proofs only. Provides:
1. Generic `OpQuery` × `ReSamp` cost preservation (`liftE_reSampI_cost`, `liftC_reSampC_cost`,
   `liftRed_reSampR_totalCost`, `liftRed2_reSampR2_totalCost`), two-stage `DEqS` / `=ᵈ` transfers
   (`evalTwoStage1_reSampR2`, `evalTwoStage1_reSampR2_coin`), and `wireSurjReSamp`.
2. Word-by-word re-sampled FS target interfaces (`fsSampFn`, `*TargetIfaceR`, `*WireSurjR`,
   `fsCoinPadIfaceR`, `fsCoinBijR`, `fsLiftCoin2R`), `FsCoin2CodeR`, `FsCompileCodeR`, and
   `compileFsRAMRedsR`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.FsReSamp

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec TwoStageRAMTransducer)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction AtomicBaseUnif atomicBaseSamplers atomicSig atomicFsOps
  coinOnlyBaseIface saltPrfTargetIface wireOtccaTargetIface slotOtccaTargetIface
  fsaeadPubTargetIface)
open _root_.CryptoGames (Party)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey IdentityKey)
open _root_.CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open _root_.CryptoVerification.LibsignalSession (FsCostedReds evalTwoStage1)
open _root_.CryptoVerification.E2E.RAM (FsPubG SlotG SaltPrfG WireG FsRAMReds)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQTbl qFree guardQ liftE liftC liftRed
  liftRed2 WireBij)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.ReductionDsl.OpQueryPad (fsCov padCoinIface coinEmb padRestC coinWireBij)
open Computational.Proofs.WordRAM.Compile.ExprCompile (ExtCode)
open Computational.Proofs.WordRAM.Compile.CompCompile (ExtCodeC)
open Computational.Proofs.WordRAM.Compile.CompileRed2 (RedCode2)
open Computational.Proofs.WordRAM.Compile.CompileSim2 (compileRed2B)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampI reSampC reSampR reSampR2)
open Computational.Proofs.WordRAM.Compile.ReSampDist (DEqS eval1_reSampR2 eval2_reSampR2)
open Computational.Proofs.WordRAM.Compile.UnifSampRand (unifSampR)
open Computational.Proofs.WordRAM.Compile.UnifSampRandAtomic (atomicBaseRand)
open Computational.Proofs.WordRAM.Session.WireSurjIso (WireSurj)
open Computational.Proofs.WordRAM.Session.LiftCompileJ (liftRestRed2)
open Computational.Proofs.WordRAM.Session.FsWireSurj (saltPrfWireBij slotOtccaWireBij
  fsaeadPubWireBij wireOtccaSurj)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblCoin fsCovCoin FsAdv1Code FsAdv2Code)

/-! ## 1. Generic `OpQuery` × `ReSamp` cost, query, and two-stage `DEqS` / `=ᵈ` transfers -/

section GenericReSampLift

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} (f : SampFn I) (E : TEmbed T T') (tbl : OpQTbl O T')

theorem liftE_reSampI_cost {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e).cost =
      (liftE I E tbl (noStbl I) e).cost := by
  induction e with
  | op o _ iha =>
    simp only [liftE]
    by_cases h : (tbl o).isSome = true
    · simp only [h, ↓reduceDIte, Comp.cost, iha]; rfl
    · simp only [h, Bool.false_eq_true, ↓reduceDIte, guardQ]
      split_ifs <;> simp only [Comp.cost, iha]
  | _ =>
    simp only [liftE, guardQ]; try split_ifs
    all_goals simp only [Comp.cost, Comp.wk1, Comp.wk2, Comp.renameM_cost, *]

theorem liftC_reSampC_cost {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampC f c)).cost =
      (liftC I E tbl (noStbl I) c).cost := by
  induction c with
  | ret e => exact liftE_reSampI_cost f E tbl e
  | sample s e =>
    simp only [reSampC, liftC, noStbl, Option.isSome_none, Bool.false_eq_true, ↓reduceDIte]
    by_cases hq : qFree tbl e = true
    · erw [hq]; rfl
    · erw [Bool.eq_false_iff.2 hq]
      show (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e).cost + (1 + I.smp.sCost s) + 1 =
        (liftE I E tbl (noStbl I) e).cost + (1 + I.smp.sCost s) + 1
      rw [liftE_reSampI_cost]
  | query g e =>
    dsimp only [reSampC, liftC]
    by_cases hq : qFree tbl e = true
    · erw [hq]; rfl
    · erw [Bool.eq_false_iff.2 hq]
      show (liftE (reSampI I f) E tbl (noStbl (reSampI I f)) e).cost + (1 + I.qCost g) + 1 =
        (liftE I E tbl (noStbl I) e).cost + (1 + I.qCost g) + 1
      rw [liftE_reSampI_cost]
  | _ =>
    simp only [reSampC, liftC]; try split_ifs
    all_goals simp only [Comp.cost, Comp.wk1, Comp.renameM_cost, liftE_reSampI_cost, *]

theorem liftRed_reSampR_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampR f R)).totalCost q =
      (liftRed I E tbl (noStbl I) R).totalCost q := by
  dsimp only [CostedReduction.totalCost, reSampR, liftRed]
  rw [liftC_reSampC_cost f E tbl R.init, liftC_reSampC_cost f E tbl R.handle,
    liftC_reSampC_cost f E tbl R.finish]; rfl

theorem liftRed2_reSampR2_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 (reSampI I f) E tbl (noStbl (reSampI I f)) (reSampR2 f R)).totalCost q =
      (liftRed2 I E tbl (noStbl I) R).totalCost q := by
  dsimp only [TwoStageCostedReduction.totalCost, reSampR2, liftRed2]
  rw [liftC_reSampC_cost f E tbl R.init, liftC_reSampC_cost f E tbl R.handlePre,
    liftC_reSampC_cost f E tbl R.chDone, liftC_reSampC_cost f E tbl R.resume,
    liftC_reSampC_cost f E tbl R.handlePost, liftC_reSampC_cost f E tbl R.finish]; rfl

theorem evalTwoStage1_reSampR2 (hf : ∀ s x, f s x =ᵈ I.smp.samp s x)
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut .unit .unit out)
    (fuel : ℕ) (dflt : aOut.denote)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    DEqS (fun n => I.fwdU n)
      (evalTwoStage1 (reSampR2 f R) fuel dflt A x)
      (evalTwoStage1 R fuel dflt A x) :=
  (eval1_reSampR2 f hf R A x fuel dflt).bind fun o =>
    eval2_reSampR2 f hf R o.2 () fuel dflt

theorem evalTwoStage1_reSampR2_coin {I₀ : Iface S unifSpec} (f₀ : SampFn I₀)
    (hf : ∀ s x, f₀ s x =ᵈ I₀.smp.samp s x)
    (hIU : ∀ n, I₀.fwdU n = (liftM (unifSpec.query n) : OracleComp unifSpec (unifSpec.Range n)))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    (R : TwoStageCostedReduction O I₀ G Cd rIn aIn aOut .unit .unit out)
    (fuel : ℕ) (dflt : aOut.denote)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    evalTwoStage1 (reSampR2 f₀ R) fuel dflt A x =ᵈ evalTwoStage1 R fuel dflt A x := by
  have hc : ∀ n, simulateQ (QueryImpl.id' unifSpec) (I₀.fwdU n) =ᵈ $[0..n] := fun n => by
    rw [hIU n, simulateQ_id']; exact EvalDistEq.refl _
  simpa only [simulateQ_id'] using
    (evalTwoStage1_reSampR2 f₀ hf R fuel dflt A x).probComp (QueryImpl.id' unifSpec) hc

/-- Transfer `WireSurj W J` to `reSampI J f` (query tags, domains, codomains, `enc` and `dec` are
definitionally unchanged by `reSampI`). -/
@[expose] def wireSurjReSamp {S : Sig} {ιW : Type} {W : OracleSpec ιW}
    {J : Iface S (unifSpec + W)} (B : WireSurj W J) (f : SampFn J) :
    WireSurj W (reSampI J f) :=
  ⟨B.toQ, B.enc_eq, B.ofQ, B.toQ_ofQ, B.ansBack, B.dec_heq, B.ansFwd, B.back_fwd, B.fwd_back⟩

end GenericReSampLift

/-! ## 2. Word-by-word re-sampled FS target interfaces & compilation -/

section Defs

variable (ℓ : ℕ) (Pt : Type) [BitCodec Pt]

/-- Word-by-word uniform sampler function replacing `atomicBaseSamplers ℓ Pt`. -/
@[expose] def fsSampFn (w : ℕ) (hw : 0 < w) :
    (s : (atomicBaseSamplers ℓ Pt).Samp) → ((atomicBaseSamplers ℓ Pt).sDom s).denote →
      ProbComp ((atomicBaseSamplers ℓ Pt).sTy s).denote :=
  fun s _ => unifSampR AtomicBaseUnif.cost (atomicBaseRand ℓ Pt w hw) s

abbrev fsaeadPubTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (fsaeadPubTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

abbrev slotOtccaTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (slotOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

abbrev saltPrfTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (saltPrfTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

abbrev wireOtccaTargetIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (wireOtccaTargetIface ℓ Pt) (fsSampFn ℓ Pt w hw)

abbrev coinOnlyBaseIfaceR (w : ℕ) (hw : 0 < w) :=
  reSampI (coinOnlyBaseIface ℓ Pt) (fsSampFn ℓ Pt w hw)

instance instIsEmptyCoinOnlyBaseIfaceRTag (w : ℕ) (hw : 0 < w) :
    IsEmpty (coinOnlyBaseIfaceR ℓ Pt w hw).Tag :=
  inferInstanceAs (IsEmpty Empty)

@[expose] def fsaeadPubWireSurjR [Inhabited Pt] (w : ℕ) (hw : 0 < w) :
    WireSurj (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (fsaeadPubWireBij ℓ Pt).toSurj (fsSampFn ℓ Pt w hw)

@[expose] def slotOtccaWireSurjR [Inhabited Pt] (w : ℕ) (hw : 0 < w) :
    WireSurj (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (slotOtccaWireBij ℓ Pt).toSurj (fsSampFn ℓ Pt w hw)

@[expose] def saltPrfWireSurjR (w : ℕ) (hw : 0 < w) :
    WireSurj SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (saltPrfWireBij ℓ Pt).toSurj (fsSampFn ℓ Pt w hw)

@[expose] def wireOtccaSurjR (w : ℕ) (hw : 0 < w) :
    WireSurj (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw) :=
  wireSurjReSamp (wireOtccaSurj ℓ Pt) (fsSampFn ℓ Pt w hw)

variable (C : Crypto) (encT : Pt → PublicKey)

/-- Padded coin-target interface over `coinOnlyBaseIfaceR`. -/
abbrev fsCoinPadIfaceR (w : ℕ) (hw : 0 < w) :=
  padCoinIface ℓ Pt (fsCovCoin ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw)

/-- Wire bijection of `fsCoinPadIfaceR` onto `sessPrimSpec ℓ Pt`. -/
@[expose] def fsCoinBijR (w : ℕ) (hw : 0 < w) :
    WireBij (sessPrimSpec ℓ Pt) (fsCoinPadIfaceR ℓ Pt C encT w hw) :=
  coinWireBij ℓ Pt (fsCovCoin ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw)

/-- Padded two-stage lift over `coinOnlyBaseIfaceR`. -/
@[expose, reducible] def fsLiftCoin2R (w : ℕ) (hw : 0 < w) {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      rIn aIn .bool .unit .unit .bool) :=
  liftRestRed2 (coinOnlyBaseIfaceR ℓ Pt w hw) (coinEmb (sessPrimSpec ℓ Pt)) (fsTblCoin ℓ Pt C encT)
    (noStbl (coinOnlyBaseIfaceR ℓ Pt w hw)) (padRestC ℓ Pt fsCov) R

/-- Compiler hole-code witness for a re-sampled two-stage FS coin-target reduction. -/
structure FsCoin2CodeR (w : ℕ) (hw : 0 < w) where
  B : Nat
  E : ExtCode (atomicFsOps ℓ Pt C encT)
  EC : ExtCodeC (atomicFsOps ℓ Pt C encT) (fsCoinPadIfaceR ℓ Pt C encT w hw)
  rc : RedCode2

/-- Compile a re-sampled two-stage FS coin-target reduction with `cd` at word width `w`. -/
@[expose] def FsCoin2CodeR.compile {w : ℕ} {hw : 0 < w} {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec (atomicSig ℓ Pt) G} {rIn aIn : Ty (atomicSig ℓ Pt)}
    (cd : FsCoin2CodeR ℓ Pt C encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt C encT) (coinOnlyBaseIfaceR ℓ Pt w hw) G Cd
      rIn aIn .bool .unit .unit .bool) : TwoStageRAMTransducer :=
  compileRed2B cd.B w cd.E cd.EC (fsLiftCoin2R ℓ Pt C encT w hw R) cd.rc

/-- Compiler hole-code bundle for all nine re-sampled fields of `FsCostedReds` at word width `w`. -/
structure FsCompileCodeR (w : ℕ) (hw : 0 < w) where
  pubRed : FsAdv1Code ℓ Pt C encT (FsPubG Pt ℓ) (fsaeadPubTargetIfaceR ℓ Pt w hw)
  prgRedZero : ℕ → FsCoin2CodeR ℓ Pt C encT w hw
  multiRed : Bool → FsAdv2Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
  slotSaltRed : ℕ → FsAdv1Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
  lSaltRed : FsAdv1Code ℓ Pt C encT SaltPrfG (saltPrfTargetIfaceR ℓ Pt w hw)
  slotWireRed : ℕ → FsAdv1Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)
  lWireRed : FsAdv1Code ℓ Pt C encT (WireG ℓ) (wireOtccaTargetIfaceR ℓ Pt w hw)
  prgRedAuth : ℕ → FsCoin2CodeR ℓ Pt C encT w hw
  multiRedAuth : Bool → FsAdv2Code ℓ Pt C encT (SlotG Pt ℓ) (slotOtccaTargetIfaceR ℓ Pt w hw)

/-- **Compiled word-RAM FS transducer bundle** from a DSL `FsCostedReds` bundle re-sampled via
`fsSampFn ℓ Pt w hw`. -/
@[expose] def compileFsRAMRedsR {idOf : Party → IdentityKey} (w : ℕ) (hw : 0 < w)
    (cd : FsCompileCodeR ℓ Pt C encT w hw) (R : FsCostedReds C protoSignalCodec ℓ encT idOf) :
    FsRAMReds where
  pubRed := cd.pubRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) R.pubRed)
  prgRedZero m := (cd.prgRedZero m).compile ℓ Pt C encT (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedZero m))
  multiRed la := (cd.multiRed la).compile ℓ Pt C encT w (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRed la))
  slotSaltRed m := (cd.slotSaltRed m).compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) (R.slotSaltRed m))
  lSaltRed := cd.lSaltRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) R.lSaltRed)
  slotWireRed m := (cd.slotWireRed m).compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) (R.slotWireRed m))
  lWireRed := cd.lWireRed.compile ℓ Pt C encT w (reSampR (fsSampFn ℓ Pt w hw) R.lWireRed)
  prgRedAuth m := (cd.prgRedAuth m).compile ℓ Pt C encT (reSampR2 (fsSampFn ℓ Pt w hw) (R.prgRedAuth m))
  multiRedAuth la :=
    (cd.multiRedAuth la).compile ℓ Pt C encT w (reSampR2 (fsSampFn ℓ Pt w hw) (R.multiRedAuth la))

end Defs

end Computational.Proofs.WordRAM.Session.FsReSamp
