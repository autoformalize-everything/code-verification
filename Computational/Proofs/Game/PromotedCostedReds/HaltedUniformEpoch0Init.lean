/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
public import Computational.Specifications.Game.StatementPqOomFlag
public import Computational.Proofs.E2E.Dsl.StartAndExtSmAux -- proof-setup: allow-public-import
import Computational.Proofs.E2E.ComposedPrefixHelpers
import Computational.Proofs.Game.PromotedCostedReds.UniformStartDistinguisherProg
import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Step
public import Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog -- proof-setup: allow-public-import
import Computational.Proofs.Tactics.RdslBoundTactic

/-!
# Tracker-Halted Oracles, State Encoding, and Initializer for `uniformStart`

Defines the `KemFailSessionTrack`-halted R-game oracles (`oracleImplRSessionTrackHalted`,
`uniformStartDistinguisherTrackHalted`) and their `ReductionDsl` state encoding, halted
initializer `initEpoch0GsTrackC`, and reverse wire lookup `findRevHonestWiresIdxE`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface Expr Comp
  bits atomicSig atomicSessionOps coinOnlyIface BV256 B UniformSamplerTag)
open CryptoGames (Party SMSchemeR)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.Ratchet (RootKey)
open CryptoGames.Ratchet.LibsignalInst (libsignalSessionSchemeFromEpoch0Keys ratchetKeyAdmissible
  configR1OnCurve)
open CryptoGames.Ratchet.LibsignalSim (kemTrackEnc)
open CryptoGames.SM (GameState ConfigR Adversary corrR
  spec noAliceCorrWhileAliceBelowEpoch10 partyEnc boolEq orE otherE pGet letE_eval)
open CryptoGames.LibsignalSession (Params Crypto ShaCompress IdentityKey PublicKey GhostState)
open CryptoGames.LibsignalSM.Proofs.Refinement (KemFailTrackState)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (MlKem spqrV1SessionUniformCoins)
open CryptoVerification.E2E (Bytes paramsIdsWithSpqr paramsV1 sessionSchemeFixedSpk
  oracleImplR_preserves_b)
open CryptoVerification.E2E.Costed (e2eSig e2eOps smRT)
open Computational.Proofs.E2E.Dsl.SmReachInv (SmListBounded SmReachBounded)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (initFixedSpkGsE)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (smRCorrE
  e2eGsTy e2eGsEnc e2eGsSt e2eGsWin e2eGsEpoch
  e2eCorrAllowedE e2eInWindowE e2eAfterCorrAllowedE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (sessPureOp
  zeroPqxdhPrims liftTy liftVal coinE2EIface liftCompCoins renComp renComp_queries renComp_cost
  renComp_eval)
open Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon (renComp_size idKeyPairLitE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedInit (kemTrackT kemTrackAtomicEnc
  initKemTrackAtomicE)
open Computational.Proofs.Game.PromotedCostedReds.KemFailRedDeliverWitness (KemTrackDeliverInv)

/-! ## Shallow tracker-halted oracles -/

section Helpers

@[expose] def sub1Ren {S : Sig} {a : Ty S} {Γ : List (Ty S)} : ∀ {u}, Var [a] u → Var (a :: Γ) u
  | _, .zero => .zero

@[expose] def callSub1C {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b : Ty S} (sub : Comp O I [a] b) (arg : Expr O Γ a) :
    Comp O I Γ b :=
  .bind (.ret arg) (renComp sub1Ren sub)

theorem callSub1C_queries {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b : Ty S} (sub : Comp O I [a] b) (arg : Expr O Γ a)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (callSub1C sub arg).queries w ws = sub.queries w ws := by
  simp [callSub1C, Comp.queries, renComp_queries]

theorem callSub1C_cost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b : Ty S} (sub : Comp O I [a] b) (arg : Expr O Γ a) :
    (callSub1C sub arg).cost = arg.cost + 1 + sub.cost + 1 := by
  simp only [callSub1C, Comp.cost, renComp_cost]

theorem callSub1C_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b : Ty S} (sub : Comp O I [a] b) (arg : Expr O Γ a) :
    (callSub1C sub arg).size = arg.size + 1 + sub.size + 1 := by
  simp only [callSub1C, Comp.size, renComp_size]

theorem callSub1C_eval {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {a b : Ty S} (sub : Comp O I [a] b) (arg : Expr O Γ a) (ρ : Env Γ) :
    (callSub1C sub arg).eval ρ = sub.eval (.cons (arg.eval ρ) .nil) := by
  unfold callSub1C; simp only [Comp.eval, pure_bind, renComp_eval]; rfl

end Helpers

section ShallowTrackHalted

export Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
  (KemFailSessionTrack initKemFailSessionTrack libsignalSessionPqrOf)
export Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog
  (transmitRSessionTrackHalted challRSessionTrackHalted deliverRSessionTrackHalted
   oracleImplRSessionTrackHalted runRSessionTrackHalted)

/-- Tracker-halted uniform-start PRG distinguisher on `(rk0, ck0)`. -/
@[expose] def uniformStartDistinguisherTrackHalted
    (P : Params Bytes (BitVec 512)) (K : MlKem) (ℓ : ℕ)
    (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) (qep : ℕ)
    (A : Adversary (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes) :
    PRGScheme.PRGAdversary (RootKey × BitVec 256) := fun rc => do
  let b ← ($ᵗ Bool : ProbComp Bool)
  let ((b', s), _) ←
    runRSessionTrackHalted libsignalSessionPqrOf P.C.F K
      (libsignalSessionSchemeFromEpoch0Keys P ℓ rc.1 rc.2) 3 qep cfg b A
  return (b == b' || s.win)

theorem oracleImplRSessionTrackHalted_epoch0Keys_eq_fixedSpk
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (ℓ Δ qep : ℕ) (rc : RootKey × BitVec 256) (spk : BitVec 256)
    (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes) :
    oracleImplRSessionTrackHalted C.F K
        (libsignalSessionSchemeFromEpoch0Keys (paramsV1 C K idA idB) ℓ rc.1 rc.2) Δ qep cfg =
      oracleImplRSessionTrackHalted C.F K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spk) Δ qep cfg :=
  rfl

end ShallowTrackHalted

/-! ## DSL state encoding and halted initializer -/

section InitHalted

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam

@[expose, reducible] def kemSessionTrackT (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (kemTrackT ℓ Pt) (.list (.prod (B (ℓ := ℓ) (Pt := Pt) 32) .bool))

/-- Combined DSL state type pairing `liftTy (Pt := Pt) (e2eGsTy ℓ)` with `kemSessionTrackT ℓ Pt`. -/
@[expose, reducible] def sessionHaltedStTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (kemSessionTrackT ℓ Pt)

@[expose] def kemSessionTrackEnc {F : ShaCompress}
    (ts : KemFailSessionTrack F Bytes) :
    (kemSessionTrackT ℓ Pt).denote :=
  (kemTrackAtomicEnc (kemTrackEnc ts.1), ts.2.map fun wp => (wp.1, partyEnc wp.2))

@[expose] def sessionHaltedEnc {F : ShaCompress}
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack F Bytes) :
    (sessionHaltedStTy ℓ Pt).denote :=
  (liftVal (Pt := Pt) (e2eGsEnc st.1), kemSessionTrackEnc st.2)

@[expose] def initEpoch0GsWithPqrE2EC (idA idB : IdentityKey) :
    Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt))
      [.prod CryptoVerification.E2E.Costed.BV256 CryptoVerification.E2E.Costed.BV256]
      (.prod (e2eGsTy ℓ) CryptoVerification.E2E.Costed.BV256) :=
  .bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) UniformSamplerTag.bool .unit)
    (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
      (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
        (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
          (.bind (Comp.sample (I := coinE2EIface (coinOnlyIface ℓ Pt)) (UniformSamplerTag.base .bv256) .unit)
            (.ret (.pair
              (initFixedSpkGsE (idKeyPairLitE idA idB)
                (.pair (.var (.succ (.succ .zero)))
                  (.pair
                    (.pair (.var (.succ (.succ (.succ (.succ (.succ .zero))))))
                      (.pair (.var (.succ .zero)) (.var .zero)))
                    (.var (.succ (.succ (.succ (.succ .zero))))))))
              (.var .zero)))))))

/-- Atomic initializer for halted `uniformStart` over `atomicSessionOps`. -/
@[expose] def initEpoch0GsTrackC (idA idB : IdentityKey) :
    Comp AOps (coinOnlyIface ℓ Pt)
      [.prod BV256 BV256]
      (.prod .unit (sessionHaltedStTy ℓ Pt)) :=
  .bind
    (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) rfl
      (initEpoch0GsWithPqrE2EC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K)
        (decT := decT) (encT := encT) idA idB))
    (.ret (.pair .unit
      (.pair (.fst .v0)
        (.pair
          (initKemTrackAtomicE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
            (encT := encT) (decT := decT) (lam := lam) (.snd .v0))
          .nil))))

local notation "mkInitTr" => initEpoch0GsTrackC (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
  (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

theorem initEpoch0GsTrackC_queries_zero (idA idB : IdentityKey) (w : Empty → ℕ) :
    (mkInitTr idA idB).queries w (fun _ => 0) = 0 :=
  HaltedEpoch0Prog.initEpoch0GsTrackC_queries_zero idA idB w

theorem initEpoch0GsTrackC_cost (idA idB : IdentityKey) :
    (mkInitTr idA idB).cost ≤ 3100000 :=
  (HaltedEpoch0Prog.initEpoch0GsTrackC_cost (ℓ := ℓ) (Pt := Pt) (C := C) (K := K) (Dh := Dh)
    (encPt := encPt) (encT := encT) (decT := decT) (lam := lam) idA idB).trans (by omega)

theorem initEpoch0GsTrackC_size_le (idA idB : IdentityKey) :
    (mkInitTr idA idB).size ≤ 5200 :=
  HaltedEpoch0Prog.initEpoch0GsTrackC_size_le idA idB

/-- Reverse index search in `honestWires` matching `honestWires.reverse.findIdx?` when
`honestWires.length ≤ q`. -/
@[expose] def findRevHonestWiresIdxE (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool)
    (wE : Expr AOps Γ (B 32)) : Expr AOps Γ (.opt .nat) :=
  .letE (.pair wiresE (.pair qBE wE))
    (.fst (.foldrB q (.fst .v0) (.pair .none (.nat 0))
      (let qOther := otherE (.fst (.snd .v2))
       let w := Expr.snd (.snd .v2)
       let wEntry := Expr.fst .v0
       let pEntry := Expr.snd .v0
       let eqW := sessPureOp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
         (decT := decT) (lam := lam) (.bytesEq 32 32) (.pair wEntry w)
       let eqSender := boolEq pEntry qOther
       let matched := Expr.and eqW eqSender
       let prevOpt := Expr.fst .v1
       let cnt := Expr.snd .v1
       let nextOpt := Expr.caseOpt prevOpt (.ite matched (.some cnt) .none) (.some .v0)
       .pair nextOpt (.add cnt (.nat 1)))))

local notation "mkFindRev" => findRevHonestWiresIdxE (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

theorem findRevHonestWiresIdxE_eval (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) (ρ : Env Γ)
    (honestWires : List (Bytes × Party)) (Q : Party) (w : Bytes)
    (hLen : honestWires.length ≤ q)
    (hwires : wiresE.eval ρ = honestWires.map fun wp => (wp.1, partyEnc wp.2))
    (hq : qBE.eval ρ = partyEnc Q) (hw : wE.eval ρ = w) :
    (mkFindRev q wiresE qBE wE).eval ρ =
      honestWires.reverse.findIdx? (fun wp => wp.1 == w && wp.2 == Q.other) := by
  unfold findRevHonestWiresIdxE; rw [letE_eval]
  rw [show (Expr.pair wiresE (.pair qBE wE)).eval ρ =
      (honestWires.map (fun wp => (wp.1, partyEnc wp.2)), (partyEnc Q, w)) by
    simp only [Expr.eval, hwires, hq, hw]]
  let p : Bytes × Party → Bool := fun wp => wp.1 == w && wp.2 == Q.other
  have hswap : ∀ (xs : List (Bytes × Party)),
      (xs.map fun wp => (wp.1, partyEnc wp.2)).foldr
        (fun x acc =>
          (Option.elim acc.1 (if (x.1 == w) && (x.2 == !partyEnc Q) then some acc.2 else none) some,
           acc.2 + 1)) (none, 0) =
      Prod.swap (xs.foldr (fun x acc =>
        (acc.1 + 1, Option.elim acc.2 (if p x then some acc.1 else none) some)) (0, none)) := by
    intro xs; induction xs with
    | nil => rfl
    | cons wp rest ih =>
      rcases wp with ⟨w', p'⟩
      simp only [List.map_cons, List.foldr_cons, ih]
      rcases rest.foldr _ (0, none) with ⟨cnt, _ | k⟩ <;>
        cases p' <;> cases Q <;> simp [p, partyEnc, Party.other, Prod.swap]
  have heqW : ∀ a b : Bytes,
      (AOps).eval (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) (a, b) = (a == b) := fun _ _ => rfl
  simp only [Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get]
  rw [List.take_of_length_le (by rw [List.length_map]; exact hLen),
    show List.foldr _ (none, 0) (honestWires.map fun wp => (wp.1, partyEnc wp.2)) =
      List.foldr (fun x acc =>
        (Option.elim acc.1 (if (x.1 == w) && (x.2 == !partyEnc Q) then some acc.2 else none) some,
         acc.2 + 1)) (none, 0) (honestWires.map fun wp => (wp.1, partyEnc wp.2)) by
      congr 1; funext ⟨_, x2⟩ ⟨acc1, _⟩; cases acc1 <;> cases x2 <;> cases Q <;>
        simp [otherE, boolEq, Expr.eval, heqW, partyEnc],
    hswap honestWires]
  exact HaltedEpoch0Step.foldr_stepRevIdx_eq_findIdx p honestWires

theorem findRevHonestWiresIdxE_cost (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) :
    (mkFindRev q wiresE qBE wE).cost ≤ wiresE.cost + qBE.cost + wE.cost + 100 * q + 20 := by
  have hop : (AOps).cost (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 64 := rfl
  rdsl_ub [findRevHonestWiresIdxE, boolEq, otherE, sessPureOp] using [hop]

theorem findRevHonestWiresIdxE_size (q : ℕ) {Γ : List (Ty ASig)}
    (wiresE : Expr AOps Γ (.list (.prod (B 32) .bool)))
    (qBE : Expr AOps Γ .bool) (wE : Expr AOps Γ (B 32)) :
    (mkFindRev q wiresE qBE wE).size ≤ wiresE.size + qBE.size + wE.size + bits q + 60 := by
  have hop : (AOps).opSize (.inl (.inl (.inl (.inl (.bytesEq 32 32))))) = 0 := rfl
  rdsl_ub [findRevHonestWiresIdxE, boolEq, otherE, sessPureOp] using [hop]

export Computational.Proofs.Game.PromotedCostedReds.HaltedEpoch0Prog (epoch0TrackInitImpl)

theorem initEpoch0GsTrackC_eval (idA idB : IdentityKey) (rc : RootKey × BitVec 256) :
    (mkInitTr idA idB).eval (.cons rc .nil) =
      Prod.map id (sessionHaltedEnc (ℓ := ℓ) (Pt := Pt)) <$>
        epoch0TrackInitImpl C K idA idB ℓ rc :=
  HaltedEpoch0Prog.initEpoch0GsTrackC_eval idA idB rc

theorem epoch0TrackInitImpl_inv (C : Crypto) (K : MlKem) (idA idB : IdentityKey)
    (ℓ : ℕ) (rc : RootKey × BitVec 256)
    {r : Unit × (GameState (GhostState Bytes) (Plain ℓ) Bytes × KemFailSessionTrack C.F Bytes)}
    (hr : r ∈ support (epoch0TrackInitImpl C K idA idB ℓ rc)) :
    SmReachBounded C K 0 r.2.1 ∧
      KemTrackDeliverInv C.F K 0 (kemTrackEnc r.2.2.1) ∧
      r.2.2.2.length ≤ 0 :=
  HaltedEpoch0Prog.epoch0TrackInitImpl_inv C K idA idB ℓ rc hr

end InitHalted

section ShallowInvariants

theorem oracleImplRSessionTrackHalted_preserves_b
    {Key St Msg RCoins C : Type} [DecidableEq Msg] [DecidableEq C] [SampleableType RCoins]
    (F : ShaCompress) (K : MlKem) (sm : SMSchemeR Key St Msg (BitVec 512) RCoins C)
    (Δ qep : ℕ) (cfg : ConfigR St Msg C)
    (sq : (spec St Msg (BitVec 512) C).Domain)
    (st : GameState St Msg C) (ts : KemFailSessionTrack F C)
    {out : ((spec St Msg (BitVec 512) C).Range sq × GameState St Msg C) × KemFailSessionTrack F C}
    (hout : out ∈ support (((oracleImplRSessionTrackHalted F K sm Δ qep cfg sq).run st).run ts)) :
    out.1.2.b = st.b := by
  rcases HaltedEpoch0Prog.oracleImplRSessionTrackHalted_step_mem F K sm Δ qep cfg sq st ts.1 ts.2
      hout with ⟨hst, _, _⟩ | ⟨hmem, _⟩
  · exact congrArg GameState.b hst
  · exact oracleImplR_preserves_b sm Δ qep cfg sq st hmem

/-- Joint invariant preservation (`SmReachBounded`, `KemTrackDeliverInv`, and `hw.length`) across
one step of `oracleImplRSessionTrackHalted`. -/
theorem oracleImplRSessionTrackHalted_inv
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (ℓ Δ qep L : ℕ) (spk : BitVec 256)
    (cfg : ConfigR (GhostState Bytes) (Plain ℓ) Bytes)
    (sq : (spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Domain)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes)
    (tr : KemFailTrackState C.F) (hw : List (Bytes × Party))
    (hReach : SmReachBounded C K L st)
    (hInv : KemTrackDeliverInv C.F K L (kemTrackEnc tr))
    (hHw : hw.length ≤ L)
    {out : ((spec (GhostState Bytes) (Plain ℓ) (BitVec 512) Bytes).Range sq ×
        GameState (GhostState Bytes) (Plain ℓ) Bytes) × KemFailSessionTrack C.F Bytes}
    (hout : out ∈ support (((oracleImplRSessionTrackHalted C.F K
        (sessionSchemeFixedSpk
          (paramsIdsWithSpqr C (spqrV1SessionUniformCoins C.F K) idA idB) ℓ spk)
        Δ qep cfg sq).run st).run (tr, hw))) :
    SmReachBounded C K (L + 1) out.1.2 ∧
      KemTrackDeliverInv C.F K (L + 1) (kemTrackEnc out.2.1) ∧
      out.2.2.length ≤ L + 1 :=
  HaltedEpoch0Prog.oracleImplRSessionTrackHalted_inv_gen C K idA idB ℓ Δ qep L spk cfg sq st
    (tr, hw) hReach hInv hHw hout

end ShallowInvariants

section CrArmE2E

set_option linter.unusedSectionVars false

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt}

local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT

@[expose] def noAliceBelow10E {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) : Expr EOps Γ .bool :=
  .not (.and (.not pE) (.lt (.fst (e2eGsEpoch gsE)) (.nat 10)))

local notation "mkNoA" => noAliceBelow10E (C := C) (K := K) (decT := decT) (encT := encT)

theorem eval_noAliceBelow10E {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) (ρ : Env Γ)
    (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (party : Party)
    (hgs : gsE.eval ρ = e2eGsEnc st) (hp : pE.eval ρ = partyEnc party) :
    (mkNoA gsE pE).eval ρ = noAliceCorrWhileAliceBelowEpoch10 st party :=
  UniformStartDistinguisherProg.eval_noAliceBelow10E gsE pE ρ st party hgs hp

theorem cost_noAliceBelow10E_le {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (pE : Expr EOps Γ .bool) :
    (mkNoA gsE pE).cost ≤ gsE.cost + pE.cost + 15 :=
  UniformStartDistinguisherProg.cost_noAliceBelow10E_le gsE pE

@[expose] def r1CrArmC {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)}
    (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) :
    Comp EOps I Γ (.prod (smRT CryptoVerification.E2E.Costed.GhostStT) (e2eGsTy ℓ)) :=
  .bind (.ret (.pair gsE crArg))
    (let gs0 : Expr EOps _ (e2eGsTy ℓ) := .fst .v0
     let p0 : Expr EOps _ .bool := .snd .v0
     let refuseCond : Expr EOps _ .bool :=
       orE (e2eGsWin gs0)
         (orE (.not (e2eCorrAllowedE q gs0 p0))
           (orE (e2eInWindowE gs0 p0) (.not (noAliceBelow10E gs0 p0))))
     .ite refuseCond
       (.ret (.pair (smRCorrE .none) gs0))
       (.ret (.pair (smRCorrE (.some (pGet (e2eGsSt gs0) p0)))
         (e2eAfterCorrAllowedE gs0 p0))))

local notation "mkR1Cr" I:arg => r1CrArmC (C := C) (K := K) (decT := decT) (encT := encT) (I := I)

theorem r1CrArmC_queries {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)} (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    ((mkR1Cr I) q gsE crArg).queries w ws = 0 :=
  UniformStartDistinguisherProg.r1CrArmC_queries q gsE crArg w ws

theorem r1CrArmC_cost {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)} (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool) :
    ((mkR1Cr I) q gsE crArg).cost ≤ gsE.cost + crArg.cost + 75 * q + 550 :=
  UniformStartDistinguisherProg.r1CrArmC_cost q gsE crArg

theorem r1CrArmC_eval {ι : Type} {T : OracleSpec ι} {I : Iface ESig T}
    (q : ℕ) {Γ : List (Ty ESig)} (gsE : Expr EOps Γ (e2eGsTy ℓ)) (crArg : Expr EOps Γ .bool)
    (ρ : Env Γ) (st : GameState (GhostState Bytes) (Plain ℓ) Bytes) (party : Party)
    (h : SmListBounded q st)
    (hgs : gsE.eval ρ = e2eGsEnc st) (harg : crArg.eval ρ = partyEnc party) :
    ((mkR1Cr I) q gsE crArg).eval ρ =
      Prod.map (fun st? => (none, (none, st?))) e2eGsEnc <$>
        I.liftP ((corrR (configR1OnCurve (ratchetKeyAdmissible protoSignalCodec decT encT))
          party).run st) :=
  UniformStartDistinguisherProg.r1CrArmC_eval q gsE crArg ρ st party h hgs harg

end CrArmE2E

end Computational.Proofs.Game.PromotedCostedReds.HaltedUniformEpoch0Init
