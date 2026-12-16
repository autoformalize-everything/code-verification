/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsCongrDsl  -- proof-setup: allow-public-import re-exported for downstream FsSim2Base/FsSim2Inst/DynFsTransfer importers
public import Computational.Proofs.WordRAM.Session.FsSimW  -- proof-setup: allow-public-import RedHoles2NYBT and AllTargetQueries appear in public signatures
public import Computational.Proofs.WordRAM.Session.FsSliceInst  -- proof-setup: allow-public-import re-exported for downstream FsSim2Base/FsSim2Inst/DynFsTransfer importers

/-!
# Phase-Granular 2-Stage Simulation Bundles (`Session/FsCongrClose`)

**Not trusted.** Defines the phase-granular 2-stage simulation bundles `FsAdv2PhaseSimRW` and
`FsCoin2PhaseSimRW` shared with `FsSim2Base` and `FsSim2Inst`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoVerification.E2E.RAM (SessPrimArgs advDflt advWire2 coinDflt coinWire2)
open MainSecurity (BitCodec GameWireCodec RAMMacros RAMSnapshot)
open ReductionDsl (BV256 GameCodec Iface TwoStageCostedReduction atomicFsOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.FsCongrClose

open Compile.CompileSim (AllGameQueries compQFit)
open Compile.Interface (AnsPred numRegs)
open Session.FsAssembly (FsAdv2Code fsLiftRest2 fsPadIface fsPadSurj)
open Session.FsReSamp (FsCoin2CodeR coinOnlyBaseIfaceR fsCoinBijR fsCoinPadIfaceR fsLiftCoin2R)
open Session.FsSimW (AllTargetQueries RedHoles2NYBT)
open Session.LiftCompile (wireBridgeT)
open Session.WireSurjIso (WireSurj)

local macro "phase2Core" J:term:max G:term:max Cd:term:max R_lift:term:max dc:term:max pc:term:max
    cd:term:max w:term:max enc:term:max A:term:max Q_in:term:max YOK:term:max Q:term:max
    wire:term:max Inv1:term:max Inv2:term:max InvP:term:max Reach1:term:max Reach2:term:max
    ReachP:term:max qF:term:max rInVal:term:max rest:term : term => `(
  @RedHoles2NYBT _ _ _ _ $J _ $G $Cd _ .unit .bool .unit .unit .bool
    $dc $pc ($cd).B $w RAMMacros.none $enc $A $Q_in $YOK ($cd).E ($cd).EC $R_lift ($cd).rc
    (($wire).withBridges (wireBridgeT $J) (wireBridgeT $J))
    $Inv1 $Inv2 $InvP $Reach1 $Reach2 $ReachP $qF $qF $rInVal ∧
  compQFit $A $Q ($R_lift).init (.cons $rInVal .nil) ∧
  (∀ n t s, $Q_in t → n < $qF → $Reach1 (n + 1) s →
    compQFit $A $Q ($R_lift).handlePre (.cons s (.cons (($Cd).qenc t) .nil))) ∧
  (∀ n s b, n ≤ $qF → $Reach1 n s →
    compQFit $A $Q ($R_lift).chDone (.cons s (.cons b .nil))) ∧
  (∀ t pv s y, $Q_in t → $YOK y → $ReachP t pv s →
    compQFit $A $Q ($R_lift).resume (.cons s (.cons pv (.cons y .nil)))) ∧
  (∀ n t s, $Q_in t → n < $qF → $Reach2 (n + 1) s →
    compQFit $A $Q ($R_lift).handlePost (.cons s (.cons (($Cd).qenc t) .nil))) ∧
  (∀ n s b y, $YOK y → n ≤ $qF → $Reach2 n s →
    compQFit $A $Q ($R_lift).finish (.cons s (.cons b (.cons y .nil)))) ∧
  $rest)

/-- Phase-granular 2-stage assumption-target simulation bundle (`multiRed`, `multiRedAuth`). -/
structure FsAdv2PhaseSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {ιW κ : Type} {W : OracleSpec ιW}
    [BitCodec W.Domain] [BitCodec (Σ t : W.Domain, W.Range t)] [∀ t, Inhabited (W t)]
    (WFit : ∀ t : W.Domain, W.Range t → Prop)
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hI : WireSurj W I)
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w qF : Nat) (cd : FsAdv2Code ℓ Pt P.C P.encT W I)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) I G Cd .unit .unit .bool .unit
      .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim :
    let J := fsPadIface ℓ Pt P.C P.encT W I
    let R_lift := fsLiftRest2 ℓ Pt P.C P.encT W I R
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred J) (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop)
      (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R_lift.σ.denote → Prop)
      (InvP : G.Domain → RAMSnapshot numRegs → R_lift.π.denote → R_lift.σ.denote → Prop)
      (Reach1 Reach2 : Nat → R_lift.σ.denote → Prop)
      (ReachP : G.Domain → R_lift.π.denote → R_lift.σ.denote → Prop),
    YOK () ∧
    phase2Core J G Cd R_lift (fsPadSurj ℓ Pt P.C P.encT W I hI).domCodec
      (fsPadSurj ℓ Pt P.C P.encT W I hI).pairCodec cd w enc A Q_in YOK Q
      (advWire2 ℓ Pt W g () ()) Inv1 Inv2 InvP Reach1 Reach2 ReachP qF ()
      ((∀ g' x', Q g' x' → A g' x' (J.dec g' x' (advDflt ℓ Pt W (J.enc g' x')))) ∧
       (∀ o x', Q (.inl (.inl o)) x' →
         ∀ u ∈ support (P.simAdv W (J.enc (.inl (.inl o)) x')),
           A (.inl (.inl o)) x' (J.dec (.inl (.inl o)) x' u)) ∧
       (∀ r x', Q (.inr r) x' →
         ∀ u ∈ support (P.simAdv W (J.enc (.inr r) x')),
           A (.inr r) x' (J.dec (.inr r) x' u)) ∧
       (∀ g₀ x', Q (.inl (.inr (.inr g₀))) x' →
         ∀ y : W.Range (hI.toQ g₀ x'), WFit (hI.toQ g₀ x') y →
           A (.inl (.inr (.inr g₀))) x' (hI.ansBack g₀ x' y)) ∧
       (∀ X, K_in X → AllGameQueries Q_in X ∧
         AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → Q g' x')
           (R_lift.eval1 (fun _ => X) () qF false >>= fun o => R_lift.eval2 o.2 () qF false)))

/-- Phase-granular 2-stage coin-target simulation bundle (`prgRedZero`, `prgRedAuth`). -/
structure FsCoin2PhaseSimRW {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] (P : SessPrimArgs ℓ Pt) {κ : Type}
    {G : OracleSpec κ} (g : GameWireCodec G) {Cd : GameCodec (atomicSig ℓ Pt) G}
    (K_in : OracleComp (unifSpec + G) Bool → Prop)
    (w : ℕ) (hw : 0 < w) (qF : ℕ) (cd : FsCoin2CodeR ℓ Pt P.C P.encT w hw)
    (R : TwoStageCostedReduction (atomicFsOps ℓ Pt P.C P.encT) (coinOnlyBaseIfaceR ℓ Pt w hw)
      G Cd (.prod BV256 BV256) .unit .bool .unit .unit .bool) : Prop where
  hB : 28 ≤ cd.B
  hwB : 23 * w + 30 ≤ 128 * cd.B
  sim :
    let J := fsCoinPadIfaceR ℓ Pt P.C P.encT w hw
    let R_lift := fsLiftCoin2R ℓ Pt P.C P.encT w hw R
    ∃ (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
      (A : AnsPred J) (Q_in : G.Domain → Prop) (YOK : Unit → Prop)
      (Q : ∀ g' : J.Tag, (J.dom g').denote → Prop),
    YOK () ∧
    (∀ g' x', Q g' x' → A g' x' (J.dec g' x' (coinDflt ℓ Pt (J.enc g' x')))) ∧
    (∀ g' x', Q g' x' → ∀ u ∈ support (P.simCoin (J.enc g' x')), A g' x' (J.dec g' x' u)) ∧
    (∀ X, K_in X → AllGameQueries Q_in X) ∧
    ∀ rc : BitVec 256 × BitVec 256,
      ∃ (Inv1 Inv2 : Nat → RAMSnapshot numRegs → R_lift.σ.denote → Prop)
        (InvP : G.Domain → RAMSnapshot numRegs → R_lift.π.denote → R_lift.σ.denote → Prop)
        (Reach1 Reach2 : Nat → R_lift.σ.denote → Prop)
        (ReachP : G.Domain → R_lift.π.denote → R_lift.σ.denote → Prop),
      phase2Core J G Cd R_lift (fsCoinBijR ℓ Pt P.C P.encT w hw).domCodec
        (fsCoinBijR ℓ Pt P.C P.encT w hw).pairCodec cd w enc A Q_in YOK Q
        (coinWire2 ℓ Pt g rc ()) Inv1 Inv2 InvP Reach1 Reach2 ReachP qF rc
        (∀ X, K_in X →
          AllTargetQueries (fun i => ∀ g' x', J.enc g' x' = i → Q g' x')
            (R_lift.eval1 (fun _ => X) rc qF false >>= fun o => R_lift.eval2 o.2 () qF false))

end Computational.Proofs.WordRAM.Session.FsCongrClose
