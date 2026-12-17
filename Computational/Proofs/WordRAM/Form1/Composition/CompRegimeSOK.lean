/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl  -- proof-setup: allow-public-import sessHTy in exported signatures
public import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs  -- proof-setup: allow-public-import subprograms in exported signatures
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import AEnv and Shp in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase  -- proof-setup: allow-public-import extSmRShp in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase  -- proof-setup: allow-public-import SOKPre in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp  -- proof-setup: allow-public-import PrefixHeadroom and step shapes in exported signatures
public import Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD  -- proof-setup: allow-public-import prefixPauseShp in exported signatures
public meta import Lean
import Computational.Proofs.E2E.Dsl.E2EStateRepr
import Computational.Proofs.E2E.Dsl.FreshnessSim
import Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux
import Computational.Proofs.E2E.Dsl.M2Interfaces
import Computational.Proofs.E2E.Dsl.M3Interfaces
import Computational.Proofs.E2E.Dsl.PqxdhSim
import Computational.Proofs.E2E.Dsl.PqxdhSimBranches
import Computational.Proofs.E2E.Dsl.PqxdhSimTypes
import Computational.Proofs.E2E.Dsl.StartAndExtSm
import Computational.Proofs.E2E.Dsl.StartAndExtSmAux
import Computational.Proofs.E2E.Dsl.TablesHonest
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQueryE2EBij
import Computational.Proofs.WordRAM.Compile.NatRangeHooks
import Computational.Proofs.WordRAM.Compile.ReSamp
import Computational.Proofs.WordRAM.Form1.Composition.CompQuerySer
import Computational.Proofs.WordRAM.Form1.Composition.Inst1
import Computational.Proofs.WordRAM.Session.OuterDFSimHooks
import Computational.Proofs.WordRAM.Session.SessLiftSOK

/-!
# Unified Explicit-Shape `SOKPre` Walker & Prefix Subprogram Closers (`CompRegimeSOK`)

Untrusted, proofs only (`std3` axioms only, `0` option raises). Consolidates all non-DR
`SOKPre` proofs for `promoteSlotKHaltedC`, `finishPrefixHaltedClampedC`, `extSmStepHaltedC`,
`kiStepHaltedClampedC`, and `localStartHaltedClampedC` via a single explicit-shape `MetaM`
walker (`sok_walk`) over `SOKPre` cut rules, replacing `HaltedPrefixReachSOKDSubA2`,
`HaltedPrefixReachSOKDSubB`, `HaltedPrefixReachSOKDSubB2`, and `SubCPart`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Composition.CompRegimeSOK

open scoped BigOperators ENNReal
open _root_.MainSecurity (BitCodec Fits)
open _root_.SignalPqxdh (QueryBudget Setup)
open CryptoVerification.E2E (e2eTargetGameCodec)
open CryptoVerification.E2E.Abstract (sessionIOBound)
open CryptoVerification.E2E.Costed (B BV256 E2ECryptoOp E2ECurveCheckOp E2EPureOp FinT IdKey
  PB PU32 U32 bundleT drKeyT e2eCurveCheckOps e2eOps e2eSig hdrT keyIndRT)
open CryptoVerification.E2E.RAM (ModelPrimArgs SessG)
open _root_.ReductionDsl (Comp Expr Ty Var atomicE2EOps atomicPureOps atomicSig
  e2eSessionTargetIface keyIndQT prefixCtxT sidT smQT)
open Computational.Proofs.E2E.Dsl.E2EStateRepr (bhE2EMirrorE e2eInstMetaTy e2eModelInstTy
  kiQueryOkE prepStartSpkE)
open Computational.Proofs.E2E.Dsl.FreshnessSim (finishPrefixClampedC)
open Computational.Proofs.E2E.Dsl.HaltedDrTrackerDsl (sessHTy)
open Computational.Proofs.E2E.Dsl.M3Interfaces (e2eDrvStateTy e2eMirrorBaseTy e2eMirrorBundleEntryTy)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogs (drvTy extSmStepHaltedC
  finishPrefixHaltedClampedC kiStepBodyClampedC kiStepHaltedClampedC localStartBodyClampedC
  localStartHaltedClampedC promoteSlotKHaltedC)
open Computational.Proofs.E2E.Dsl.HaltedPrefixSubprogsAux (castExpr liftE2EExpr
  liftE2EOp liftE2EOp_cod liftE2EOp_dom liftPureOp liftSessionComp)
open Computational.Proofs.E2E.Dsl.PqxdhSim (pqxdh1KeyRealStepClampedC pqxdhRevealSpkStepC
  pqxdhTestStepC)
open Computational.Proofs.E2E.Dsl.PqxdhSimBranches (acceptNoOpkBFuel acceptOpkBFuel corruptBFuel
  genOpkBFuel genSpkBFuel initPrin1KeyBFuel initiateCFuel registerB revealBFuel revealSpkBFuel
  ro1KeyRealB testBFuel)
open Computational.Proofs.E2E.Dsl.PqxdhSimTypes (E2EPqxdhHooks Ext acceptKeysC bindV caseSumV
  checkProvCFuel checkSeenEFuel eCaseOpt eLet e2eInitiatorEntryTy e2eKeyIndStateTy e2eOpkEntryTy
  e2ePrincipalEntryTy e2eRespEntryTy e2eSpkBundleEntryTy findHonestCFuel isTestableEFuel
  orE partnerC partnerRandKeyCFuel recordRespCFuel sBytes32C sDrKey96C
  sKemKeyGenC sRandom64C sidEqE sidKeyE v)
open Computational.Proofs.E2E.Dsl.StartAndExtSm (bhE2EDrvInstCleanE corrTblE extSmStepC
  filterDeliverE filterInjectE filterSmQueryE finishStartSpkC forwardExtSmC promoteSlotKC)
open Computational.Proofs.E2E.Dsl.StartAndExtSmAux (bhE2EGuardE finishStartSlotE
  guardCheckPrinOpkE guardFindBundleE guardOpkAvailableE hdrEqE initFixedSpkAliceE
  initFixedSpkBobE initFixedSpkGsE listGetOptE listSetE listSnocE)
open Computational.Proofs.E2E.Dsl.TablesHonest (e2eCryptoOp e2eCurveOp e2ePureOp)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (liftCtx liftSort liftTy liftVar)
open Computational.Proofs.ReductionDsl.OpQuery (guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQueryE2EBij (modelRawTbl)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps Shp le_refl)
open Computational.Proofs.WordRAM.Compile.NatRangeHooks (genOpHooks lenCap ofB)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC)
open Computational.Proofs.WordRAM.Form1.Composition.AutoCompHaltedPrefixSOKBase (E2EExprS
  aenv_get_succ aenv_get_zero bits_128 bits_1536 bits_1568 bits_160 bits_192 bits_256 bits_3168
  bits_32 bits_64 bits_96 decide_ghostJoin17 e2ePureHooksG_eq_fast extSmRShp
  fastE2EPureHooksG fastOuterOpShp fastOuterPureHooks instElStepShp_mono liftVar_succ liftVar_zero
  outerPureHooks_eq_fast pnat1568_val pnat1_val pnat3168_val pnat_add_val
  pqxdhHk shpLe_list_mk shpLe_opt shpLe_prod_mk shpLe_sum_mk
  sokPre_e2e_and sokPre_e2e_anyB sokPre_e2e_caseOpt sokPre_e2e_caseSum sokPre_e2e_cons
  sokPre_e2e_findB sokPre_e2e_fst sokPre_e2e_inl sokPre_e2e_inr sokPre_e2e_ite sokPre_e2e_letE
  sokPre_e2e_mapB sokPre_e2e_not sokPre_e2e_or sokPre_e2e_pair sokPre_e2e_snd sokPre_e2e_some
  sokPre_e2e_var_eq sokPre_initKemFailSessionTrackE2EE sokPre_listSnocE sokPre_op_any
  sokPre_ret_appendL sokPre_sess_anyM sokPre_sess_bind sokPre_sess_caseOpt
  sokPre_sess_caseSum sokPre_sess_findM sokPre_sess_ite sokPre_snocAtomicE sokPre_var
  wireTightBaseShp_mono wireTightShp_mono)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDBase (SOKPre e2ePreOpObl
  e2ePureHooksG envSatG_get qFreeE2E sokG_bind sokG_renameM sokG_ret sokPre_bind
  sokPre_lift1Comp sokPre_mono sokPre_of_qFree_ret sokPre_qFree_ret sokPre_ret_caseOpt
  sokPre_ret_pair sokPre_sample_e2e_aux tightenShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixReachSOKDShp (PrefixHeadroom
  capsLinear caps_of_capsLinear drvStepShp drvStepShp_mono e2eCryptoOpShp
  e2eCurveOpShp e2ePureIoLin e2ePureOpDispatch e2ePureOpIo e2ePureOpIoOf_eq e2ePureOpIo_le_lin
  e2ePureOpLinOk e2ePureOpShp e2ePureOpShpOf e2ePureOpShpOf_eq e2ePureOp_pred_cast fitBLin
  gsStepShp gsStepShp_mono initEntryStepShp instElStepShp kiRespShp mirSendElShp mirStepShp
  natInputsLe prefixStepShp prinEntryStepShp respEntryStepShp sessHStepShp sessHStepShp_mono
  shp_zero_le sokPre_corrTblE sokPre_filterFoldrB sokPre_listGetOptE sokPre_listSetE
  sokPre_ret_fst sokPre_ret_inl sokPre_ret_snd stStepShp stStepShp_mono wireTightBaseShp
  wireTightShp)
open Computational.Proofs.WordRAM.Form1.Composition.HaltedPrefixSOKD (prefixPauseShp)
open Computational.Proofs.WordRAM.Session.OuterDFSimHooks (isOuterPureExtra)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (isSessPureOverride sessCap sessPureShp
  setBaseE)

/-! ## §1. Compact Explicit-Shape `SOKPre` Cut Lemmas -/

section CutLemmas

variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt]
  {MP : ModelPrimArgs ℓ Pt} {hw0 : 0 < w}
  {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}

local notation "Ex" t:arg => E2EExprS ℓ MP Γ t
local notation "LT" t:arg => liftTy (Pt := Pt) t
local notation "SokE" e:arg U:arg => SOKPre w ℓ capS MP hw0 ε (Comp.ret (liftE2EExpr (Pt := Pt) e)) U

private theorem sokPre_castExpr {Γ₀ : List (Ty (atomicSig ℓ Pt))}
    {t₁ t₂ : Ty (atomicSig ℓ Pt)} (h : t₁ = t₂) {ε₀ : AEnv Γ₀}
    {e : Expr (atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT) Γ₀ t₁} {U : Shp t₁}
    (he : SOKPre w ℓ capS MP hw0 ε₀ (.ret e) U) :
    SOKPre w ℓ capS MP hw0 ε₀ (.ret (castExpr h e)) (cast (congrArg Shp h) U) := by
  cases h; exact he

private theorem sokPre_e2e_unit : SokE (Expr.unit : Ex .unit) () :=
  sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩

private theorem sokPre_e2e_bool (bv : Bool) : SokE (Expr.bool bv : Ex .bool) () :=
  sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩

private theorem sokPre_e2e_none {a : Ty (e2eSig ℓ)} {Sa : Shp (LT a)} :
    SokE (Expr.none : Ex (.opt a)) Sa :=
  sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, trivial⟩

private theorem sokPre_e2e_nil {a : Ty (e2eSig ℓ)} {L : ℕ} {Sa : Shp (LT a)} :
    SokE (Expr.nil : Ex (.list a)) (L, Sa) :=
  sokPre_of_qFree_ret rfl fun _ _ _ => ⟨trivial, Nat.zero_le _, fun _ hm => nomatch hm⟩

private theorem sokPre_e2e_nil_zero {a : Ty (e2eSig ℓ)} {Sel : Shp (LT a)} :
    SokE (Expr.nil : Ex (.list a)) (0, Sel) :=
  sokPre_e2e_nil

private theorem sokPre_e2e_nat (k U : ℕ) (hF : Fits w k) (hle : k ≤ U) :
    SokE (Expr.nat k : Ex .nat) U :=
  sokPre_of_qFree_ret rfl fun _ _ _ => ⟨hF, hle⟩

private theorem sokPre_e2e_len {a : Ty (e2eSig ℓ)} {l : Ex (.list a)} {L : ℕ} {Sel : Shp (LT a)}
    (hl : SokE l (L, Sel)) : SokE (.len l) L := by
  by_cases hqf : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) (.len l)) = true
  · have hql : qFree (modelRawTbl ℓ Pt (SessG ℓ) MP) (liftE2EExpr (Pt := Pt) l) = true := hqf
    exact sokPre_of_qFree_ret hqf fun _ hF hS =>
      let ⟨fl, sl⟩ := sokPre_qFree_ret hql hl hF hS; ⟨fl, sl.1⟩
  · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ, liftE2EExpr] at hqf ⊢
    rw [ite_eq_right hqf]
    exact sokG_bind hl (sokG_ret fun ρ _ hS => ⟨trivial, (envSatG_get ℓ Pt _ ρ .zero hS).1⟩)

local macro "sokPre_bin_pf" e:term "," ha:ident "," hb:ident "," qFn:term "," rFn:term : tactic => do
  let lId := Lean.mkIdent `ℓ; let ptId := Lean.mkIdent `Pt; let mpId := Lean.mkIdent `MP
  `(tactic| (
    by_cases hqf : qFree (modelRawTbl $lId $ptId (SessG $lId) $mpId) (liftE2EExpr (Pt := $ptId) $e) = true
    · obtain ⟨hqa, hqb⟩ := Bool.and_eq_true_iff.1 hqf
      exact sokPre_of_qFree_ret hqf fun _ hF hS =>
        ($qFn) (sokPre_qFree_ret hqa $ha hF hS) (sokPre_qFree_ret hqb $hb hF hS)
    · dsimp only [SOKPre, reSampC, liftC, liftE, guardQ, liftE2EExpr] at hqf ⊢
      rw [ite_eq_right hqf]
      exact sokG_bind $ha (sokG_bind (sokG_renameM (fun _ v => .succ v) (fun _ _ => rfl) $hb)
        (sokG_ret fun ρ _ hS =>
          ($rFn) (envSatG_get $lId $ptId _ ρ (.succ .zero) hS) (envSatG_get $lId $ptId _ ρ .zero hS)))))

private theorem sokPre_e2e_eqN {a bE : Ex .nat} {Sa Sb : ℕ} (ha : SokE a Sa) (hb : SokE bE Sb) :
    SokE (.eqN a bE) () := by
  sokPre_bin_pf (.eqN a bE), ha, hb, (fun p q => ⟨⟨p.1, q.1⟩, trivial⟩), (fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩)

private theorem sokPre_e2e_lt {a bE : Ex .nat} {Sa Sb : ℕ} (ha : SokE a Sa) (hb : SokE bE Sb) :
    SokE (.lt a bE) () := by
  sokPre_bin_pf (.lt a bE), ha, hb, (fun p q => ⟨⟨p.1, q.1⟩, trivial⟩), (fun _ _ => ⟨⟨trivial, trivial⟩, trivial⟩)

private theorem sokPre_e2e_add {a bE : Ex .nat} {Sa Sb : ℕ} (hFit : Fits w (Sa + Sb))
    (ha : SokE a Sa) (hb : SokE bE Sb) : SokE (.add a bE) (Sa + Sb) := by
  sokPre_bin_pf (.add a bE), ha, hb,
    (fun p q => ⟨⟨p.1, q.1, Nat.lt_of_le_of_lt (Nat.add_le_add p.2 q.2) hFit⟩, Nat.add_le_add p.2 q.2⟩),
    (fun sa sb => ⟨⟨trivial, trivial, Nat.lt_of_le_of_lt (Nat.add_le_add sa sb) hFit⟩, Nat.add_le_add sa sb⟩)

private theorem sokPre_e2e_sub {a bE : Ex .nat} {Sa Sb : ℕ} (ha : SokE a Sa) (hb : SokE bE Sb) :
    SokE (.sub a bE) Sa := by
  sokPre_bin_pf (.sub a bE), ha, hb, (fun p q => ⟨⟨p.1, q.1⟩, (Nat.sub_le _ _).trans p.2⟩),
    (fun sa _ => ⟨⟨trivial, trivial⟩, (Nat.sub_le _ _).trans sa⟩)

private theorem sokPre_e2e_tget {a : Ty (e2eSig ℓ)} {tE : Ex (.tbl a)} {kE : Ex .nat}
    {St : Shp (LT a)} {Sk : ℕ} (ht : SokE tE St) (hk : SokE kE Sk) : SokE (.tget tE kE) St := by
  sokPre_bin_pf (.tget tE kE), ht, hk, (fun p q => ⟨⟨p.1, q.1⟩, p.2 _⟩), (fun st _ => ⟨⟨trivial, trivial⟩, st _⟩)

private theorem sokPre_e2e_appendL {a : Ty (e2eSig ℓ)} {K L₁ L₂ L' : ℕ} {Sel : Shp (LT a)}
    {xs ys : Ex (.list a)} (hK : Fits w K) (hL : min K (L₁ + L₂) ≤ L')
    (hxs : SokE xs (L₁, Sel)) (hys : SokE ys (L₂, Sel)) :
    SokE (.appendL K xs ys) (L', Sel) :=
  sokPre_ret_appendL hK hL hxs hys

private theorem e2ePureOpLinOk_ne_u64 {ℓ linCap ioLinCap : ℕ} {Pt : Type}
    (p : E2EPureOp) (hp : p ≠ .u64ToNat) (s : Shp (liftTy (Pt := Pt) (p.dom ℓ)))
    (h : e2ePureOpLinOk ℓ linCap ioLinCap Pt p s) :
    natInputsLe linCap (liftTy (Pt := Pt) (p.dom ℓ)) s ∧
      capsLinear linCap (liftTy (Pt := Pt) (p.cod ℓ)) (e2ePureOpShp ℓ Pt p s) ∧
      e2ePureIoLin ℓ Pt p s ≤ ioLinCap := by
  cases p <;> first | exact False.elim (hp rfl) | exact h

private theorem ioLin_div_bound {nIO d c K : ℕ} (hc : c ≤ 120 * d) (hK : c * K ≤ 2 ^ 48) :
    c * (nIO / d + K) ≤ 120 * nIO + 2 ^ 48 := by
  rw [Nat.mul_add]
  exact Nat.add_le_add
    ((Nat.mul_le_mul_right _ hc).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 120 (Nat.mul_div_le _ d))) hK

end CutLemmas

section OpLemmas

variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt] [Zero Pt]
  (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
  (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
  {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}
include MP H hcap8ℓ hcapFit

local notation "nIO" => sessionIOBound ℓ qep n
local notation "Ex" t:arg => E2EExprS ℓ MP Γ t
local notation "LT" t:arg => liftTy (Pt := Pt) t
local notation "SokE" e:arg U:arg => SOKPre w ℓ capS MP H.hw0 ε (Comp.ret (liftE2EExpr (Pt := Pt) e)) U
local notation "SokC" c:arg U:arg => SOKPre w ℓ capS MP H.hw0 ε (liftSessionComp (Pt := Pt) c) U
local notation "WT" l:arg bC:arg t:arg => wireTightShp ℓ (2 ^ 32) l bC (liftTy (Pt := Pt) t)
local notation "WTB" bC:arg s:arg => wireTightBaseShp ℓ bC s
local notation "SOK_E" => H.sokPre_e2e MP hcap8ℓ hcapFit
local notation "SOK_S" => H.sokPre_sess MP hcap8ℓ hcapFit
local notation "sokOp" => sokPre_op_any MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit

private theorem sokPre_e2e_pureOp (p : E2EPureOp)
    {a : Ex (p.dom ℓ)} {Sa : Shp (LT (p.dom ℓ))} {U : Shp (LT (p.cod ℓ))}
    (ha : SokE a Sa) (hlin : e2ePureOpLinOk ℓ H.linCap H.ioLinCap Pt p Sa)
    (hle : Shp.Le (LT (p.cod ℓ)) (e2ePureOpShpOf ℓ Pt (fastE2EPureHooksG ℓ Pt) p Sa) U) :
    SokE (e2ePureOp p a) U := by
  have hle' : Shp.Le (LT (p.cod ℓ)) (e2ePureOpShp ℓ Pt p Sa) U := by
    rw [e2ePureOpShp, e2ePureHooksG_eq_fast]; exact hle
  have h25 : Fits w (2 ^ 25) := H.fits_const (by decide)
  have h192 : H.linCap < 2 ^ 192 :=
    lt_of_lt_of_le (H.fits_linear le_rfl) (Nat.pow_le_pow_right (by decide) H.hw192)
  let op : (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op := Sum.inl p
  let hdom : liftTy (Pt := Pt) (p.dom ℓ) = (atomicPureOps ℓ Pt).dom (liftPureOp p) :=
    liftE2EOp_dom (Pt := Pt) op
  let hcod : liftTy (Pt := Pt) (p.cod ℓ) = (atomicPureOps ℓ Pt).cod (liftPureOp p) :=
    liftE2EOp_cod (Pt := Pt) op
  have hShpEq : cast (congrArg Shp hcod.symm)
      ((e2ePureHooksG ℓ Pt).opShp (liftPureOp p) (cast (congrArg Shp hdom) Sa)) =
      e2ePureOpShp ℓ Pt p Sa :=
    e2ePureOpShpOf_eq (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (e2ePureHooksG ℓ Pt) p Sa
  have hIoEq : (e2ePureHooksG ℓ Pt).opIo (liftPureOp p) (cast (congrArg Shp hdom) Sa) =
      e2ePureOpIo ℓ Pt p Sa :=
    e2ePureOpIoOf_eq (P := MP.P) (C := MP.sp.C) (K := MP.sp.K)
      (decT := MP.sp.decT) (encT := MP.sp.encT) (e2ePureHooksG ℓ Pt) p Sa
  have hCapsEq := e2ePureOp_pred_cast (Caps w) hcod.symm
    ((e2ePureHooksG ℓ Pt).opShp (liftPureOp p) (cast (congrArg Shp hdom) Sa))
  have hObl : e2ePreOpObl w ℓ (liftE2EOp (Pt := Pt) op) (cast (congrArg Shp hdom) Sa) := by
    change Caps w ((atomicPureOps ℓ Pt).cod (liftPureOp p))
        ((e2ePureHooksG ℓ Pt).opShp (liftPureOp p) (cast (congrArg Shp hdom) Sa)) ∧
      Fits w (opFitsK * w *
        ((e2ePureHooksG ℓ Pt).opIo (liftPureOp p) (cast (congrArg Shp hdom) Sa) + 1))
    rw [hCapsEq, hShpEq, hIoEq]
    by_cases hu : p = .u64ToNat
    · subst hu
      exact ⟨H.fits_const (by decide : 2 ^ 64 - 1 < 2 ^ 64),
        H.fits_opIo ((e2ePureOpIo_le_lin h192 .u64ToNat Sa trivial).trans hlin)⟩
    · have hp := e2ePureOpLinOk_ne_u64 p hu Sa hlin
      exact ⟨caps_of_capsLinear h25 (fun _ hx => H.fits_linear hx) _ _ hp.2.1,
        H.fits_opIo ((e2ePureOpIo_le_lin h192 p Sa hp.1).trans hp.2.2)⟩
  have hStep : SOKPre w ℓ capS MP H.hw0 ε
      (.ret (Expr.op (Sum.inl (Sum.inl (liftPureOp p))) (castExpr hdom (liftE2EExpr (Pt := Pt) a))))
      ((e2ePureHooksG ℓ Pt).opShp (liftPureOp p) (cast (congrArg Shp hdom) Sa)) :=
    sokOp (Sum.inl (Sum.inl (liftPureOp p))) (sokPre_castExpr hdom ha) hObl (le_refl _ _)
  dsimp only [e2ePureOp, liftE2EExpr]
  exact sokPre_mono (by rw [hShpEq]; exact hle') (sokPre_castExpr hcod.symm hStep)

local notation "SOK_P" => sokPre_e2e_pureOp MP H hcap8ℓ hcapFit

local macro "e2e_fast_hooks_dsimp" : tactic => `(tactic|
  dsimp only [fastE2EPureHooksG, fastOuterPureHooks, fastOuterOpShp, isOuterPureExtra,
    isSessPureOverride, sessPureShp, setBaseE, genOpHooks, ofB, sessCap, lenCap,
    atomicPureOps, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.PB, _root_.ReductionDsl.PU32, _root_.ReductionDsl.U32, tightenShp])

local macro "e2e_io_lin_dsimp" : tactic => `(tactic|
  dsimp only [e2ePureIoLin, liftPureOp, E2EPureOp.dom, PB, PU32,
    _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.PB, _root_.ReductionDsl.PU32,
    _root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef,
    _root_.ReductionDsl.AtomicSort.ioCap, fitBLin, liftTy, liftSort, PrefixHeadroom.ioLinCap])

local macro "e2e_pure_lin_dsimp" : tactic => `(tactic| (
  dsimp only [e2ePureOpLinOk, e2ePureOpShp, e2ePureOpShpOf, e2ePureOpDispatch, e2ePureIoLin,
    natInputsLe, capsLinear, fitBLin, liftPureOp, E2EPureOp.dom, E2EPureOp.cod, FinT, PB, PU32, U32,
    atomicPureOps, _root_.ReductionDsl.AtomicPureOp.dom, _root_.ReductionDsl.AtomicPureOp.cod,
    _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.PB, _root_.ReductionDsl.PU32,
    _root_.ReductionDsl.U32, _root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef,
    _root_.ReductionDsl.AtomicSort.ioCap, liftTy, liftSort,
    PrefixHeadroom.linCap, PrefixHeadroom.ioLinCap]
  rw [e2ePureHooksG_eq_fast]
  e2e_fast_hooks_dsimp))

local macro "e2e_pure_shp_dsimp" : tactic => `(tactic| (
  dsimp only [e2ePureOpShpOf, e2ePureOpDispatch, liftPureOp, E2EPureOp.cod, PB, PU32, U32,
    liftTy, liftSort, Shp.Le]
  e2e_fast_hooks_dsimp))

local macro "wire_op_pf" op:term "," ha:ident "," shp:term : tactic => do
  let mp := Lean.mkIdent `MP; let h := Lean.mkIdent `H; let h8 := Lean.mkIdent `hcap8ℓ
  let hf := Lean.mkIdent `hcapFit; let hn := Lean.mkIdent `hnIO18
  `(tactic| (
    have $hn := ($h).hnIO_18
    refine sokPre_e2e_pureOp $mp $h $h8 $hf $op $ha ?_ $shp
    dsimp only [e2ePureOpLinOk]; e2e_dsimp_shapes1; e2e_dsimp_shapes2
    simp only [_root_.ReductionDsl.AtomicPureOp.cost, true_and]
    all_goals (try (repeat' fast_shp_step))
    all_goals omega))

private theorem sokPre_e2e_parsePreKeyWire {a : Ex (B 32)} (ha : SokE a (WTB nIO (.bytes 32))) :
    SokE (e2ePureOp .parsePreKeyWire a)
      (show Shp (.opt (LT (.prod U32 (.prod hdrT (B 32))))) from
        ((1, 32), (WT 0 (2 ^ 17) hdrT, WTB nIO (.bytes 32)))) := by
  wire_op_pf .parsePreKeyWire, ha, (by e2e_shp_tac)

private theorem sokPre_e2e_wireInnerBytes {a : Ex (B 32)} (ha : SokE a (WTB nIO (.bytes 32))) :
    SokE (e2ePureOp .wireInnerBytes a) (show Shp (.opt (LT (B 32))) from WTB nIO (.bytes 32)) := by
  wire_op_pf .wireInnerBytes, ha, (by e2e_shp_tac)

private theorem sokPre_e2e_splitWhisperWire {a : Ex (B 32)} (ha : SokE a (WTB nIO (.bytes 32))) :
    SokE (e2ePureOp .splitWhisperWire a) (show Shp (.opt (LT (B 32))) from WTB nIO (.bytes 32)) := by
  wire_op_pf .splitWhisperWire, ha, (by e2e_shp_tac)

private theorem sokPre_e2e_partneredInnerBytes {a : Ex (.prod .bool (.prod U32 (.prod hdrT (B 32))))}
    (ha : SokE a ((), ((1, 32), (WT 0 (2 ^ 17) hdrT, WTB nIO (.bytes 32))))) :
    SokE (e2ePureOp .partneredInnerBytes a) (show Shp (.opt (LT (B 32))) from WTB nIO (.bytes 32)) := by
  wire_op_pf .partneredInnerBytes, ha, (by e2e_shp_tac)

private theorem sokPre_e2e_checkShortCiphertext {a : Ex (.prod (B 32) (.opt (B 32)))}
    (ha : SokE a (WTB nIO (.bytes 32), WTB nIO (.bytes 32))) :
    SokE (e2ePureOp .checkShortCiphertext a) () := by
  wire_op_pf .checkShortCiphertext, ha, trivial

private theorem sokPre_e2e_pbytesEq (m k : ℕ+) (hm : m.val ≤ 3168) (hk : k.val ≤ 3168)
    {a : Ex (.prod (PB m) (PB k))} {s₁ s₂ : ℕ × ℕ}
    (hs₁ : s₁.1 ≤ nIO / 8 + 2 ^ 30) (hs₂ : s₂.1 ≤ nIO / 8 + 2 ^ 30) (ha : SokE a (s₁, s₂)) :
    SokE (e2ePureOp (.pbytesEq m k) a) () := by
  refine SOK_P (.pbytesEq m k) ha ⟨⟨trivial, trivial⟩, trivial, ?_⟩ trivial
  e2e_io_lin_dsimp
  exact (Nat.mul_le_mul (by omega : _ ≤ 300) (by omega : _ ≤ nIO / 8 + 2 ^ 31)).trans
    (ioLin_div_bound (by decide) (by decide))

private theorem sokPre_e2e_finVal (N : ℕ) (hN : N ≤ 2 ^ 32)
    {oE : Ex (FinT N)} {s : ℕ × ℕ} (hs : s.1 ≤ 128) (ho : SokE oE s) :
    SokE (e2ePureOp (.finVal N) oE) (2 ^ 32) := by
  have hnIO18 := H.hnIO_18
  refine SOK_P (.finVal N) ho ?_ (by e2e_pure_shp_dsimp; exact (Nat.sub_le N 1).trans hN)
  e2e_pure_lin_dsimp
  exact ⟨trivial, ((Nat.sub_le N 1).trans (by omega : N ≤ 1000 * nIO)).trans (Nat.le_add_right _ _),
    (by omega : (1 + 1) * (s.1 + 1 + 1) ≤ 2 ^ 48).trans (Nat.le_add_left _ _)⟩

private theorem sokPre_e2e_pu32Eq {a : Ex (.prod PU32 PU32)}
    {s₁ s₂ : ℕ × ℕ} (hs₁ : s₁.1 ≤ 4) (hs₂ : s₂.1 ≤ 4) (ha : SokE a (s₁, s₂)) :
    SokE (e2ePureOp .pu32Eq a) () := by
  refine SOK_P .pu32Eq ha ⟨⟨trivial, trivial⟩, trivial, ?_⟩ trivial
  e2e_io_lin_dsimp
  exact ((Nat.mul_le_mul_left 4 (by omega : max s₁.1 s₂.1 + 1 + 1 ≤ 6)).trans
    (by decide : 4 * 6 ≤ 2 ^ 48)).trans (Nat.le_add_left _ _)

private theorem sokPre_e2e_pbytesLen (m : ℕ+) (hm : m.val ≤ 3168) {a : Ex (PB m)}
    {s₁ : ℕ × ℕ} (hs₁ : s₁.1 ≤ nIO / 8 + 2 ^ 20) (ha : SokE a s₁) :
    SokE (e2ePureOp (.pbytesLen m) a) (m.val * s₁.1) := by
  have hnIO18 := H.hnIO_18
  refine SOK_P (.pbytesLen m) ha ?_ (by e2e_pure_shp_dsimp; exact le_rfl)
  e2e_pure_lin_dsimp
  have hcap : 3168 * (nIO / 8 + 2 ^ 20) ≤ 1000 * nIO := by
    rw [Nat.mul_add]
    have hA : 3168 * (nIO / 8) ≤ 400 * nIO :=
      (Nat.mul_le_mul_right _ (by decide : 3168 ≤ 400 * 8)).trans
        (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 400 (Nat.mul_div_le _ 8))
    omega
  have hbits : _root_.ReductionDsl.bits m.val ≤ 16 := by
    have h1 := Nat.log_mono_right (b := 2) (by omega : m.val ≤ 2 ^ 12)
    rw [Nat.log_pow (by omega)] at h1; simp only [_root_.ReductionDsl.bits]; omega
  exact ⟨trivial, ((Nat.mul_le_mul hm hs₁).trans hcap).trans (Nat.le_add_right _ _),
    (Nat.mul_le_mul (by omega : _ ≤ 150) (by omega : _ ≤ nIO / 8 + 2 ^ 21)).trans
      (ioLin_div_bound (by decide) (by decide))⟩

private theorem sokPre_e2e_pbytesLit (m : ℕ+) (bs : List UInt8) (hm : m.val ≤ 64) (hbs : bs.length ≤ m.val)
    {a : Ex .unit} (ha : SokE a ()) : SokE (e2ePureOp (.pbytesLit m bs) a) (1, 9 * m.val + 1) := by
  have hnIO18 := H.hnIO_18
  refine SOK_P (.pbytesLit m bs) ha ?_ ?_
  · e2e_pure_lin_dsimp
    exact ⟨trivial, by omega, (Nat.mul_le_mul (by omega : _ ≤ 10) (by omega : _ ≤ 200)).trans
      ((by decide : 10 * 200 ≤ 2 ^ 48).trans (Nat.le_add_left _ _))⟩
  · e2e_pure_shp_dsimp; have hpos := m.pos
    exact ⟨(Nat.min_le_left _ _).trans (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by omega))), by omega⟩

private theorem sokPre_e2e_pbytesCat (m k : ℕ+) (hm : m.val ≤ 200) (hk : k.val ≤ 200) (hmk : 32 ≤ (m + k).val)
    {a : Ex (.prod (PB m) (PB k))} {s₁ s₂ : ℕ × ℕ}
    (ha1 : s₁.1 ≤ 20000) (hb1 : s₁.2 ≤ 2 ^ 20) (ha2 : s₂.1 ≤ 20000) (hb2 : s₂.2 ≤ 2 ^ 20)
    (ha : SokE a (s₁, s₂)) : SokE (e2ePureOp (.pbytesCat m k) a) (20000, s₁.2 + s₂.2 - 1) := by
  have hnIO18 := H.hnIO_18
  refine SOK_P (.pbytesCat m k) ha ?_ ?_
  · e2e_pure_lin_dsimp; simp only [pnat_add_val]
    exact ⟨⟨trivial, trivial⟩, (by omega : s₁.2 + s₂.2 - 1 ≤ 1000 * nIO).trans (Nat.le_add_right _ _),
      (Nat.mul_le_mul (by omega : _ ≤ 40) (by omega : _ ≤ 21000)).trans
        ((by decide : 40 * 21000 ≤ 2 ^ 48).trans (Nat.le_add_left _ _))⟩
  · e2e_pure_shp_dsimp
    have hd2 : ((s₁.2 + s₂.2 - 1) / 9) / (m + k).val ≤ (2 ^ 21 / 9) / 32 :=
      (Nat.div_le_div_right (Nat.div_le_div_right (by omega))).trans (Nat.div_le_div_left hmk (by decide))
    exact ⟨(Nat.min_le_right _ _).trans ((Nat.add_le_add_right hd2 1).trans (by decide)), le_rfl⟩

private theorem sokPre_e2e_pbytesWiden (m k : ℕ+) (hm : m.val ≤ 200) (hk : k.val ≤ 1600)
    {a : Ex (PB m)} {s₁ : ℕ × ℕ} (ha1 : s₁.1 ≤ nIO / 288 + 20000) (hb1 : s₁.2 ≤ nIO + 2 ^ 20)
    (ha : SokE a s₁) : SokE (e2ePureOp (.pbytesWiden m k) a) (s₁.2 / 9 / (m + k).val + 1, s₁.2) := by
  have hnIO18 := H.hnIO_18
  refine SOK_P (.pbytesWiden m k) ha ?_ (by e2e_pure_shp_dsimp; exact ⟨Nat.min_le_right _ _, le_rfl⟩)
  e2e_pure_lin_dsimp; simp only [pnat_add_val]
  exact ⟨trivial, (by omega : s₁.2 ≤ 1000 * nIO).trans (Nat.le_add_right _ _),
    (Nat.mul_le_mul (by omega : _ ≤ 70) (by omega : _ ≤ nIO / 288 + 21801)).trans
      (ioLin_div_bound (by decide) (by decide))⟩

private theorem sokPre_e2e_pbytesCons (tag : UInt8) (k : ℕ+) (hk32 : 32 ≤ k.val) (hk : k.val ≤ 1600)
    {a : Ex (PB k)} {s₁ : ℕ × ℕ} (ha1 : s₁.1 ≤ nIO / 288 + 2) (hb1 : s₁.2 ≤ nIO)
    (ha : SokE a s₁) : SokE (e2ePureOp (.pbytesCons tag k) a) (nIO / 288 + 2, s₁.2 + 9) := by
  have hnIO18 := H.hnIO_18
  refine SOK_P (.pbytesCons tag k) ha ?_ ?_
  · e2e_pure_lin_dsimp; simp only [pnat_add_val, pnat1_val]
    exact ⟨trivial, (by omega : s₁.2 + 9 ≤ 1000 * nIO).trans (Nat.le_add_right _ _),
      (Nat.mul_le_mul (by omega : _ ≤ 120) (by omega : _ ≤ nIO / 288 + 1604)).trans
        (ioLin_div_bound (by decide) (by decide))⟩
  · e2e_pure_shp_dsimp; simp only [pnat_add_val, pnat1_val]
    refine ⟨(Nat.min_le_right _ _).trans ?_, le_rfl⟩
    rw [Nat.div_div_eq_div_mul]
    have h1 : (s₁.2 + 9) / (9 * (k.val + 1)) ≤ (nIO + 9) / (9 * 32) :=
      (Nat.div_le_div_right (by omega)).trans (Nat.div_le_div_left (by omega) (by decide))
    omega

private theorem sokPre_e2e_u32Lit (v : BitVec 32) {a : Ex .unit} (ha : SokE a ()) :
    SokE (e2ePureOp (.u32Lit v) a) (1, 32) := by
  have hnIO18 := H.hnIO_18
  refine SOK_P (.u32Lit v) ha ?_ (by e2e_pure_shp_dsimp; exact ⟨le_rfl, le_rfl⟩)
  e2e_pure_lin_dsimp; exact ⟨trivial, by omega, by omega⟩

local macro "u32_of_nat_pf" op:term "," ha:ident : tactic => do
  let mp := Lean.mkIdent `MP; let h := Lean.mkIdent `H; let h8 := Lean.mkIdent `hcap8ℓ
  let hf := Lean.mkIdent `hcapFit; let hn := Lean.mkIdent `hnIO18
  `(tactic| (
    have $hn := ($h).hnIO_18
    refine sokPre_e2e_pureOp $mp $h $h8 $hf $op $ha ?_ (by e2e_pure_shp_dsimp; exact ⟨le_rfl, le_rfl⟩)
    e2e_pure_lin_dsimp
    exact ⟨(by omega : _ ≤ 1000 * _).trans (Nat.le_add_right _ _), by omega,
      (by decide : (1 + 1) * (192 + 1 + 1) ≤ 2 ^ 48).trans (Nat.le_add_left _ _)⟩))

private theorem sokPre_e2e_u32OfNat {a : Ex .nat} {s : ℕ} (hs : s ≤ 2 ^ 32) (ha : SokE a s) :
    SokE (e2ePureOp .u32OfNat a) (1, 32) := by u32_of_nat_pf .u32OfNat, ha

private theorem sokPre_e2e_pu32OfNat {a : Ex .nat} {s : ℕ} (hs : s ≤ 2 ^ 32) (ha : SokE a s) :
    SokE (e2ePureOp .pu32OfNat a) (1, 32) := by u32_of_nat_pf .pu32OfNat, ha

private theorem sokPre_e2e_curveOp (cc : E2ECurveCheckOp)
    {a : Ex ((e2eCurveCheckOps ℓ MP.sp.decT MP.sp.encT).dom cc)}
    {Sa : Shp (LT ((e2eCurveCheckOps ℓ MP.sp.decT MP.sp.encT).dom cc))} (ha : SokE a Sa) :
    SokE (e2eCurveOp cc a) (e2eCurveOpShp ℓ Pt (decT := MP.sp.decT) (encT := MP.sp.encT) cc) := by
  let op : (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op := Sum.inr (Sum.inl cc)
  let hdom := liftE2EOp_dom (Pt := Pt) op; let hcod := liftE2EOp_cod (Pt := Pt) op
  cases cc <;> (
    dsimp only [e2eCurveOp, liftE2EExpr]
    exact sokPre_castExpr hcod.symm (sokOp _ (sokPre_castExpr hdom ha) rfl trivial))

private theorem sokPre_e2e_cryptoOp (c : E2ECryptoOp)
    {a : Ex (c.dom ℓ)} {Sa : Shp (LT (c.dom ℓ))} {U : Shp (LT (c.cod ℓ))} (ha : SokE a Sa)
    (hle : Shp.Le (LT (c.cod ℓ)) (e2eCryptoOpShp ℓ Pt (P := MP.P) (C := MP.sp.C)
      (K := MP.sp.K) (decT := MP.sp.decT) (encT := MP.sp.encT) c) U) :
    SokE (e2eCryptoOp c a) U := by
  let op : (e2eOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT).Op := Sum.inr (Sum.inr c)
  let hdom := liftE2EOp_dom (Pt := Pt) op; let hcod := liftE2EOp_cod (Pt := Pt) op
  cases c <;> (
    dsimp only [e2eCryptoOp, liftE2EExpr]
    exact sokPre_mono hle (sokPre_castExpr hcod.symm (sokOp _ (sokPre_castExpr hdom ha) rfl (le_refl _ _))))

private theorem sokPre_sBytes32C : SokC (sBytes32C (pqxdhHk ℓ MP)) (2, 577) := by
  have hnIO18 := H.hnIO_18; exact SOK_S (by e2e_lin_tac) (by e2e_shp_tac)

local notation "sok32" => sokPre_sBytes32C MP H hcap8ℓ hcapFit

section
attribute [local irreducible] SOKPre

private theorem sokPre_sRandom64C :
    SokC (sRandom64C (pqxdhHk ℓ MP)) (WTB (2 ^ 17) (.pbytes 64)) := by
  have hnIO18 := H.hnIO_18; unfold sRandom64C; dsimp only [bindV, v, pqxdhHk]
  refine sokPre_sess_bind (Γ := Γ) (sokPre_sBytes32C (Γ := Γ) MP H hcap8ℓ hcapFit)
    (sokPre_sess_bind (Γ := PB 32 :: Γ) (sokPre_sBytes32C (Γ := PB 32 :: Γ) MP H hcap8ℓ hcapFit) ?_)
  refine sokPre_e2e_pureOp MP H hcap8ℓ hcapFit (.pbytesCat 32 32) (Γ := PB 32 :: PB 32 :: Γ)
    (sokPre_e2e_pair (Γ := PB 32 :: PB 32 :: Γ)
      (sokPre_e2e_var_eq (Pt := Pt) (Γ := PB 32 :: PB 32 :: Γ) rfl)
      (sokPre_e2e_var_eq (Pt := Pt) (Γ := PB 32 :: PB 32 :: Γ) rfl)) ?_ ?_
  · e2e_pure_lin_dsimp
    simp only [Ext.wk, liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ, pnat_add_val]
    exact ⟨⟨trivial, trivial⟩,
      (by omega : 577 + 577 - 1 ≤ 1000 * sessionIOBound ℓ qep n).trans (Nat.le_add_right _ _),
      (by decide : _ ≤ 2 ^ 48).trans (Nat.le_add_left _ _)⟩
  · e2e_pure_shp_dsimp; dsimp only [wireTightBaseShp]
    simp only [Ext.wk, liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ, pnat_add_val]
    exact ⟨(Nat.min_le_right _ _).trans (by decide), by decide⟩

private theorem sokPre_sDrKey96C : SokC (sDrKey96C (pqxdhHk ℓ MP)) (WT 0 (2 ^ 17) drKeyT) := by
  unfold sDrKey96C; dsimp only [bindV, v]
  refine sokPre_sess_bind (Γ := Γ) (sokPre_sBytes32C (Γ := Γ) MP H hcap8ℓ hcapFit)
    (sokPre_sess_bind (Γ := PB 32 :: Γ) (sokPre_sBytes32C (Γ := PB 32 :: Γ) MP H hcap8ℓ hcapFit)
      (sokPre_sess_bind (Γ := PB 32 :: PB 32 :: Γ)
        (sokPre_sBytes32C (Γ := PB 32 :: PB 32 :: Γ) MP H hcap8ℓ hcapFit) ?_))
  refine sokPre_mono ?_ (sokPre_e2e_pair (Γ := PB 32 :: PB 32 :: PB 32 :: Γ)
    (sokPre_e2e_var_eq (Pt := Pt) (Γ := PB 32 :: PB 32 :: PB 32 :: Γ) rfl)
    (sokPre_e2e_pair (Γ := PB 32 :: PB 32 :: PB 32 :: Γ)
      (sokPre_e2e_var_eq (Pt := Pt) (Γ := PB 32 :: PB 32 :: PB 32 :: Γ) rfl)
      (sokPre_e2e_var_eq (Pt := Pt) (Γ := PB 32 :: PB 32 :: PB 32 :: Γ) rfl)))
  dsimp only [wireTightShp, wireTightBaseShp, liftTy, liftSort, drKeyT, PB, Shp.Le]
  simp only [Ext.wk, liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ]; decide

private theorem sokPre_sKemKeyGenC :
    SokC (sKemKeyGenC (pqxdhHk ℓ MP)) (WT 0 (2 ^ 17) (.prod (PB 1568) (PB 3168))) := by
  unfold sKemKeyGenC; dsimp only [bindV, v, pqxdhHk]
  refine sokPre_sess_bind (Γ := Γ) (sokPre_sRandom64C MP H hcap8ℓ hcapFit)
    (sokPre_e2e_cryptoOp MP H hcap8ℓ hcapFit .kemKeyGen (Γ := PB 64 :: Γ)
      (sokPre_e2e_var_eq (Pt := Pt) (Γ := PB 64 :: Γ) rfl) ?_)
  dsimp only [e2eCryptoOpShp, wireTightShp, wireTightBaseShp, liftTy, liftSort,
    E2ECryptoOp.cod, PB, Shp.Le, pnat1568_val, pnat3168_val]; decide

end

private theorem sokPre_sess_sample_bool :
    SokC (.sample (I := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      _root_.ReductionDsl.UniformSamplerTag.bool .unit) () :=
  sokPre_sample_e2e_aux (ε := ε) MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit .bool .unit trivial trivial trivial

private theorem sokPre_sess_sample_bv256 :
    SokC (.sample (I := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      (_root_.ReductionDsl.UniformSamplerTag.base .bv256) .unit) (1, 256) :=
  sokPre_sample_e2e_aux (ε := ε) MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit (.base .bv256) .unit
    trivial trivial (le_refl _ _)

private theorem sokPre_filterFoldrB' {τ : Ty (e2eSig ℓ)} {K L : ℕ} {Sel : Shp (LT τ)}
    {l : Ex (.list τ)} {cond : E2EExprS ℓ MP (τ :: .list τ :: Γ) .bool}
    (hqfl : qFreeE2E l = true) (hqfc : qFreeE2E cond = true) (hK : Fits w K)
    (hl : SokE l (L, Sel))
    (hcond : ∀ j < min K L,
      SOKPre w ℓ capS MP H.hw0 (Γ := liftCtx (Pt := Pt) (τ :: .list τ :: Γ))
        (.cons Sel (.cons (j, Sel) ε)) (.ret (liftE2EExpr (Pt := Pt) cond)) ()) :
    SokE (.foldrB K l .nil (.ite cond (.cons .v0 .v1) .v1)) (min K L, Sel) :=
  sokPre_filterFoldrB MP H.hw64 H.hw192 H.hPt512 hcap8ℓ hcapFit hqfl hqfc hK hl hcond

private theorem sokPre_forwardExtSmC {sqE : Ex CryptoVerification.E2E.Costed.smQT}
    (hsq : SokE sqE (WT 0 nIO CryptoVerification.E2E.Costed.smQT)) :
    SokC (forwardExtSmC sqE) (extSmRShp w ℓ capS Pt) := by
  unfold forwardExtSmC; dsimp only [caseSumV, bindV, v, Ext.wk]
  exact sokPre_sess_caseSum hsq
    (SOK_S (by e2e_lin_tac) (by dsimp only [extSmRShp]; e2e_shp_tac))
    (SOK_S (by e2e_lin_tac) (by dsimp only [extSmRShp]; e2e_shp_tac))

end OpLemmas

section StPreResp
variable (S : Setup) (ℓ nIO : ℕ) (Pt : Type)

local notation "W9" l:arg t:arg => wireTightShp ℓ (2 ^ 32) l (9 * nIO + 2 ^ 17) (liftTy (Pt := Pt) t)
local notation "WB9" s:arg => wireTightBaseShp ℓ (9 * nIO + 2 ^ 17) s

private def stPreRespShp (u uOut : ℕ) : Shp (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S)) :=
  ((),
   ((4 * u, (2 ^ 32, prinEntryStepShp ℓ nIO Pt)),
    ((4 * u, ((2 ^ 32, 2 ^ 32), W9 0 e2eSpkBundleEntryTy)),
     ((4 * uOut, ((2 ^ 32, (2 ^ 32, 2 ^ 32)), W9 0 e2eOpkEntryTy)),
      ((4 * u, initEntryStepShp S ℓ nIO Pt),
       ((4 * u, respEntryStepShp S ℓ nIO Pt),
        ((4 * uOut, (2 ^ 32, (2 ^ 32, 2 ^ 32))),
         ((4 * uOut, (2 ^ 32, (2 ^ 32, 2 ^ 32))),
          (W9 (4 * uOut) (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32))))),
           (W9 (4 * u) (.list (.prod (PB 192) drKeyT)),
            (4 * u, (WB9 (.pbytes 32), WB9 (.pbytes 32)))))))))))))

private theorem stPreRespShp_le_stStepShp {u uOut : ℕ} (hu : u ≤ uOut) :
    Shp.Le (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S))
      (stPreRespShp S ℓ nIO Pt u uOut) (stStepShp S ℓ nIO uOut Pt) := by
  have h4 : 4 * u ≤ 4 * uOut := Nat.mul_le_mul_left 4 hu
  exact ⟨trivial, ⟨⟨h4, le_refl _ _⟩, ⟨⟨h4, le_refl _ _⟩, ⟨le_refl _ _, ⟨⟨h4, le_refl _ _⟩,
    ⟨⟨h4, le_refl _ _⟩, ⟨le_refl _ _, ⟨le_refl _ _, ⟨le_refl _ _,
    ⟨wireTightShp_mono le_rfl h4 le_rfl _, ⟨h4, le_refl _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

private theorem stStepShp_le_stPreRespShp {u uOut : ℕ} (hu : u ≤ uOut) :
    Shp.Le (liftTy (Pt := Pt) (e2eKeyIndStateTy ℓ S))
      (stStepShp S ℓ nIO u Pt) (stPreRespShp S ℓ nIO Pt u uOut) := by
  have h4 : 4 * u ≤ 4 * uOut := Nat.mul_le_mul_left 4 hu
  exact ⟨trivial, ⟨le_refl _ _, ⟨le_refl _ _, ⟨⟨h4, le_refl _ _⟩, ⟨le_refl _ _, ⟨le_refl _ _,
    ⟨⟨h4, le_refl _ _⟩, ⟨⟨h4, le_refl _ _⟩, ⟨wireTightShp_mono le_rfl h4 le_rfl _,
    ⟨le_refl _ _, le_refl _ _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end StPreResp

/-! ## §2. Fast Explicit-Shape `MetaM` `SOKPre` Walker (`sok_walk`) -/

section SokWalkMeta

open Lean Meta Elab Tactic

private meta partial def unliftCtx? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e := (← instantiateMVars e).consumeMData
  if e.isAppOfArity ``liftCtx 3 then return some e.getAppArgs[2]!
  if e.isAppOfArity ``List.cons 3 then
    let hd := (← instantiateMVars e.getAppArgs[1]!).consumeMData
    if hd.isAppOfArity ``liftTy 3 then
      if let some tl' ← unliftCtx? e.getAppArgs[2]! then
        return some (← mkAppM ``List.cons #[hd.getAppArgs[2]!, tl'])
  return none

private meta def applySOK (g : MVarId) (lem : Lean.Expr) : MetaM (List MVarId) := do
  g.withContext do
    let gty := (← instantiateMVars (← g.getType)).consumeMData
    let (mvars, binderInfos, concl) ← forallMetaTelescopeReducing (← inferType lem)
    if gty.isAppOf ``SOKPre && concl.isAppOf ``SOKPre then
      let ga := gty.getAppArgs; let ca := concl.getAppArgs
      if ga.size == 12 && ca.size == 12 then
        for idx in [0, 2, 3, 4, 5] do let _ ← isDefEq ca[idx]! ga[idx]!
        if !(← isDefEq ca[7]! ga[7]!) then
          let c7 := (← instantiateMVars ca[7]!).consumeMData
          if c7.isAppOfArity ``liftCtx 3 && c7.getAppArgs[2]!.isMVar then
            if let some gΓ ← unliftCtx? ga[7]! then let _ ← isDefEq c7.getAppArgs[2]! gΓ
        let _ ← isDefEq ca[8]! ga[8]!; let _ ← isDefEq ca[10]! ga[10]!
    unless ← isDefEq concl gty do
      throwTacticEx `sok_walk g m!"applySOK failed:\n  {concl}\nvs\n  {gty}"
    for i in [:mvars.size] do
      if binderInfos[i]!.isInstImplicit then
        let mvid := mvars[i]!.mvarId!
        unless ← mvid.isAssigned do
          if let .some inst ← trySynthInstance (← mvid.getType) then mvid.assign inst
    g.assign (mkAppN lem mvars)
    let mut nonDep : List MVarId := []; let mut dep : List MVarId := []
    for i in [:mvars.size] do
      let mvid := mvars[i]!.mvarId!
      if !(← mvid.isAssigned) && !(← mvid.isDelayedAssigned) then
        let mut isDep := false
        for j in [i+1:mvars.size] do
          if (← instantiateMVars (← inferType mvars[j]!)).containsMVar mvid then
            isDep := true; break
        if isDep then dep := dep ++ [mvid] else nonDep := nonDep ++ [mvid]
    return nonDep ++ dep

private meta def applyConst (g : MVarId) (nm : Name) : MetaM (List MVarId) := do
  let lem ← mkConstWithFreshMVarLevels nm
  if (← instantiateMVars (← g.getType)).consumeMData.isAppOf ``SOKPre then
    applySOK g lem
  else
    g.apply lem

private meta def fail {α : Type} (g : MVarId) (msg : MessageData) : MetaM α :=
  throwTacticEx `sok_walk g msg

private meta def goalTy (g : MVarId) : MetaM Lean.Expr :=
  return (← instantiateMVars (← g.getType)).consumeMData

private meta def dslStopSet : Std.HashSet Name :=
  Std.HashSet.ofList [
    ``e2ePureOp, ``e2eCurveOp, ``e2eCryptoOp,
    ``sBytes32C, ``sRandom64C, ``sDrKey96C, ``sKemKeyGenC,
    ``orE, ``listGetOptE, ``listSetE, ``listSnocE, ``corrTblE, ``forwardExtSmC]

private meta def exprVarSet : Std.HashSet Name :=
  Std.HashSet.ofList [``pqxdhHk, ``Expr.v0, ``Expr.v1, ``Expr.v2, ``Expr.v3, ``Expr.v4, ``Expr.v5, ``Expr.v6]

private meta def unfoldDslHead? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e ← instantiateMVars e
  let some c := e.getAppFn.constName? | return none
  if dslStopSet.contains c ||
      !(c.toString.startsWith "Computational.Proofs.E2E.Dsl." || exprVarSet.contains c) then
    return none
  return (← unfoldDefinition? e).map (·.headBeta)

private meta def shpHeadSet : Std.HashSet Name :=
  Std.HashSet.ofList [
    ``prefixStepShp, ``drvStepShp, ``mirStepShp, ``stStepShp, ``stPreRespShp, ``sessHStepShp,
    ``gsStepShp, ``prinEntryStepShp, ``initEntryStepShp, ``respEntryStepShp, ``instElStepShp,
    ``mirSendElShp, ``kiRespShp, ``extSmRShp, ``wireTightShp, ``prefixPauseShp,
    ``e2eCryptoOpShp, ``e2eCurveOpShp, ``Shp.zero]

private meta def unfoldHeadIf (set : Std.HashSet Name) (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e ← instantiateMVars e
  let some c := e.getAppFn.constName? | return none
  if !set.contains c then return none
  return (← unfoldDefinition? e).map (·.headBeta)

private meta partial def reduceVar (v : Lean.Expr) : MetaM Lean.Expr := do
  let v ← instantiateMVars v
  match v.getAppFnArgs with
  | (``Ext.wk, #[ℓ, Γ, _, ext, τ, x]) =>
      match (← whnfR ext).getAppFnArgs with
      | (``Ext.refl, _) => reduceVar x
      | (``Ext.step, #[_, _, Δ', σ, ext']) =>
          let inner ← reduceVar (mkApp6 v.getAppFn ℓ Γ Δ' ext' τ x)
          mkAppOptM ``Var.succ #[none, none, none, some σ, some inner]
      | _ => return v
  | (``Var.succ, #[a0, a1, a2, a3, x]) => return mkApp5 v.getAppFn a0 a1 a2 a3 (← reduceVar x)
  | _ => return v

private meta def unfoldTyAlias? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e ← instantiateMVars e
  let some c := e.getAppFn.constName? | return none
  let cs := c.toString
  if !(cs.startsWith "Computational.Proofs.E2E.Dsl." ||
      cs.startsWith "CryptoVerification.E2E.Costed." ||
      cs.startsWith "Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables." ||
      (cs.startsWith "ReductionDsl." && !cs.startsWith "ReductionDsl.Ty.")) then return none
  return (← unfoldDefinition? e).map (·.headBeta)

private meta partial def reduceOuterTy? (ty : Lean.Expr) (fuel : Nat := 12) : MetaM (Option Lean.Expr) := do
  if fuel == 0 then return none
  let ty ← whnfR ty
  if ty.isAppOfArity ``Ty.prod 3 || ty.isAppOfArity ``Ty.sum 3 || ty.isAppOfArity ``Ty.list 2 ||
      ty.isAppOfArity ``Ty.opt 2 || ty.isAppOfArity ``Ty.base 2 || ty.isAppOf ``Ty.nat ||
      ty.isAppOf ``Ty.bool || ty.isAppOf ``Ty.unit then
    return some ty
  if ty.isAppOf ``liftTy && ty.getAppArgs.size ≥ 3 then
    if let some inner' ← unfoldTyAlias? ty.getAppArgs[2]! then
      return ← reduceOuterTy? (mkAppN ty.getAppFn (ty.getAppArgs.set! 2 inner')) (fuel - 1)
  if let some ty' ← unfoldTyAlias? ty then return ← reduceOuterTy? ty' (fuel - 1)
  return none

private meta partial def stripWrap (u : Lean.Expr) : MetaM Lean.Expr := do
  let u ← instantiateMVars u
  if u.isMData then stripWrap u.mdataExpr!
  else if u.isLet then stripWrap (u.letBody!.instantiate1 u.letValue!)
  else if u.isAppOfArity ``id 2 then stripWrap u.getAppArgs[1]!
  else return u

private meta def projPair? (s : Lean.Expr) : Option (Bool × Lean.Expr) :=
  match s with
  | .proj ``Prod 0 inner => some (true, inner)
  | .proj ``Prod 1 inner => some (false, inner)
  | _ =>
    if s.isAppOfArity ``Prod.fst 3 then some (true, s.getAppArgs[2]!)
    else if s.isAppOfArity ``Prod.snd 3 then some (false, s.getAppArgs[2]!)
    else none

private meta partial def splitPairShp? (s : Lean.Expr) (fuel : Nat := 16) :
    MetaM (Option (Lean.Expr × Lean.Expr)) := do
  if fuel == 0 then return none
  let s ← stripWrap s
  if let some (isFst, inner) := projPair? s then
    if let some (a, b) ← splitPairShp? inner (fuel - 1) then
      return ← splitPairShp? (if isFst then a else b) (fuel - 1)
  if s.isAppOfArity ``Prod.mk 4 then return some (s.getAppArgs[2]!, s.getAppArgs[3]!)
  let splitTyApp (idx : Nat) (listLen : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
    let args := s.getAppArgs
    if let some ty ← reduceOuterTy? args[idx]! then
      match ty.getAppFnArgs with
      | (``Ty.prod, #[_, a, b]) | (``Ty.sum, #[_, a, b]) =>
          return some (mkAppN s.getAppFn (args.set! idx a), mkAppN s.getAppFn (args.set! idx b))
      | (``Ty.list, #[_, a]) => return some (listLen, mkAppN s.getAppFn (args.set! idx a))
      | _ => return none
    return none
  if s.isAppOf ``wireTightShp && s.getAppArgs.size ≥ 6 then
    if let some r ← splitTyApp 5 s.getAppArgs[2]! then return some r
  if s.isAppOf ``Shp.zero && s.getAppArgs.size ≥ 2 then
    if let some r ← splitTyApp 1 (mkNatLit 0) then return some r
  if let some s' ← unfoldHeadIf shpHeadSet s then
    return ← splitPairShp? ((← reduceRecMatcher? s').getD s') (fuel - 1)
  return none

private meta partial def reduceWireLeaf (s : Lean.Expr) (fuel : Nat := 12) : MetaM Lean.Expr := do
  if fuel == 0 then return s
  let s ← stripWrap s
  if let some (isFst, inner) := projPair? s then
    if let some (a, b) ← splitPairShp? inner then
      return ← reduceWireLeaf (if isFst then a else b) (fuel - 1)
  if s.isAppOf ``wireTightShp && s.getAppArgs.size ≥ 6 then
    let args := s.getAppArgs
    if let some ty ← reduceOuterTy? args[5]! then
      match ty.getAppFnArgs with
      | (``Ty.opt, #[_, a]) => return ← reduceWireLeaf (mkAppN s.getAppFn (args.set! 5 a)) (fuel - 1)
      | (``Ty.base, #[_, bs]) => return ← mkAppM ``wireTightBaseShp #[args[0]!, args[3]!, bs]
      | (``Ty.nat, _) => return args[1]!
      | (``Ty.bool, _) | (``Ty.unit, _) => return mkConst ``Unit.unit
      | _ => return s
  return s

private meta partial def normShpProj (s : Lean.Expr) : MetaM Lean.Expr := do
  let s ← instantiateMVars s
  if let some (isFst, inner) := projPair? s then
    if let some (a, b) ← splitPairShp? (← normShpProj inner) then
      return ← normShpProj (if isFst then a else b)
  return s

private meta partial def lookupVarShp (ε v : Lean.Expr)
    (varHyps : Array (Lean.Expr × Lean.Expr × Lean.Expr)) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let ε ← instantiateMVars ε
  let v ← reduceVar v
  match ε.getAppFnArgs, v.getAppFnArgs with
  | (``AEnv.cons, #[_, _, _, s, _]), (``Var.zero, _) =>
      let s' ← normShpProj s; return some (s', ← mkEqRefl s')
  | (``AEnv.cons, #[_, _, _, _, ε']), (``Var.succ, #[_, _, _, _, v']) => lookupVarShp ε' v' varHyps
  | _, _ =>
      for (vh, sh, h) in varHyps do
        if (← withReducible (isDefEq vh v)) then return some (sh, h)
      return none

private meta def withSpeculative (x : TermElabM Unit) : TermElabM Bool := do
  let saved ← saveState
  let savedMsgs ← modifyGetThe Core.State fun st => (st.messages, { st with messages := {} })
  try
    x
    if !(← getThe Core.State).messages.hasErrors then
      modifyThe Core.State fun st => { st with messages := savedMsgs ++ st.messages }
      return true
  catch _ => pure ()
  saved.restore
  modifyThe Core.State fun st => { st with messages := savedMsgs }
  return false

private meta def clearSokHyps (g : MVarId) : MetaM MVarId := do
  let fvars ← g.withContext do
    let mut out : Array FVarId := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty := (← instantiateMVars ldecl.type).consumeMData
      if ty.isAppOf ``SOKPre || ty.isAppOf ``Fits then out := out.push ldecl.fvarId
    return out
  fvars.reverse.foldlM (fun g fv => try g.clear fv catch _ => pure g) g

private meta def tryTac (g : MVarId) (tac : TSyntax `tactic) : TermElabM Bool :=
  withSpeculative do
    let rest ← Lean.Elab.Term.withoutErrToSorry <| Tactic.run g (withoutRecover (evalTactic tac))
    unless rest.isEmpty do throwError "unclosed subgoals"
    let pf ← instantiateMVars (mkMVar g)
    if pf.hasSorry || pf.hasExprMVar then throwError "incomplete proof"

private meta partial def closeShpLe (g : MVarId) (depth : Nat := 0) : TermElabM Unit := do
  if depth > 60 then fail g "closeShpLe depth exceeded"
  let g ← if depth == 0 then clearSokHyps g else pure g
  g.withContext do
    let ty ← goalTy g
    if ty.isAppOfArity ``Shp.Le 4 then
      let tyArg := ty.getAppArgs[1]!
      let s1 ← reduceWireLeaf ty.getAppArgs[2]!
      let s2 ← reduceWireLeaf ty.getAppArgs[3]!
      let g ← if s1 != ty.getAppArgs[2]! || s2 != ty.getAppArgs[3]! then
        g.change (mkAppN ty.getAppFn ((ty.getAppArgs.set! 2 s1).set! 3 s2)) (checkDefEq := false)
      else pure g
      let mut tryRefl := s1 == s2
      if !tryRefl && s2.isMVar then tryRefl ← isDefEq s2 s1
      if !tryRefl && (s1.hasExprMVar || s2.hasExprMVar) then tryRefl ← withReducible (isDefEq s2 s1)
      if tryRefl then
        if ← tryTac g (← `(tactic| exact le_refl _ _)) then return
      if s1.isAppOf ``Shp.zero then
        if ← tryTac g (← `(tactic| exact shp_zero_le _ _)) then return
      let monoRules : Array (Name × Name × TSyntax `tactic) := #[
        (``wireTightShp, ``wireTightShp, ← `(tactic| exact wireTightShp_mono (by omega) (by omega) (by omega) _)),
        (``wireTightBaseShp, ``wireTightBaseShp, ← `(tactic| exact wireTightBaseShp_mono _ (by omega))),
        (``stStepShp, ``stStepShp, ← `(tactic| exact stStepShp_mono _ _ _ _ (by omega))),
        (``stPreRespShp, ``stStepShp, ← `(tactic| exact stPreRespShp_le_stStepShp _ _ _ _ (by omega))),
        (``stStepShp, ``stPreRespShp, ← `(tactic| exact stStepShp_le_stPreRespShp _ _ _ _ (by omega))),
        (``drvStepShp, ``drvStepShp, ← `(tactic| exact drvStepShp_mono _ _ _ _ _ (by omega))),
        (``instElStepShp, ``instElStepShp, ← `(tactic| exact instElStepShp_mono (by omega))),
        (``sessHStepShp, ``sessHStepShp, ← `(tactic| exact sessHStepShp_mono (by omega))),
        (``gsStepShp, ``gsStepShp, ← `(tactic| exact gsStepShp_mono (by omega)))]
      for (n1, n2, tac) in monoRules do
        if s1.isAppOf n1 && s2.isAppOf n2 then
          if ← tryTac g tac then return
      if ← tryTac g (← `(tactic| exact trivial)) then return
      if let some tyOut ← reduceOuterTy? tyArg then
        let mkChg (a b : Lean.Expr) :=
          g.change (mkAppN ty.getAppFn (ty.getAppArgs.set! 1 tyOut |>.set! 2 a |>.set! 3 b)) (checkDefEq := false)
        match tyOut.getAppFnArgs with
        | (``Ty.unit, _) | (``Ty.bool, _) => if ← tryTac g (← `(tactic| exact trivial)) then return
        | (``Ty.nat, _) =>
            let g' ← mkChg s1 s2
            if s2.isMVar then
              if ← tryTac g' (← `(tactic| exact le_refl _ _)) then return
            if ← tryTac g' (← `(tactic| (dsimp only [Shp.Le]; omega))) then return
            fail g' m!"could not close nat Shp.Le:\n{← g'.getType}"
        | (``Ty.opt, _) =>
            let [g1] ← applyConst (← mkChg s1 s2) ``shpLe_opt | fail g "shpLe_opt failed"
            closeShpLe g1 (depth + 1); return
        | (``Ty.prod, _) | (``Ty.sum, _) | (``Ty.list, _) =>
            if let (some (a1, b1), some (a2, b2)) := (← splitPairShp? s1, ← splitPairShp? s2) then
              let lem := if tyOut.isAppOf ``Ty.prod then ``shpLe_prod_mk
                else if tyOut.isAppOf ``Ty.sum then ``shpLe_sum_mk else ``shpLe_list_mk
              let g' ← mkChg (← mkAppM ``Prod.mk #[a1, b1]) (← mkAppM ``Prod.mk #[a2, b2])
              let [g1, g2] ← applyConst g' lem | fail g' m!"{lem} failed"
              closeShpLe g1 (depth + 1); closeShpLe g2 (depth + 1); return
        | (``Ty.base, _) =>
            if ← tryTac g (← `(tactic| (
              dsimp only [Shp.Le, wireTightBaseShp, e2eCryptoOpShp]; try e2e_pnat_simp
              (try simp only [Nat.div_div_eq_div_mul, Nat.reduceMul]); exact ⟨by omega, by omega⟩))) then return
        | _ => pure ()
    else
      if ty.isAppOfArity ``LE.le 4 && ty.getAppArgs[3]!.isMVar then
        if ← tryTac g (← `(tactic| exact Nat.le_refl _)) then return
      for tac in #[← `(tactic| exact trivial), ← `(tactic| omega), ← `(tactic| exact shp_zero_le _ _)] do
        if ← tryTac g tac then return
    if ← tryTac g (← `(tactic| e2e_shp_tail)) then return
    fail g m!"could not close Shp.Le goal:\n{← g.getType}"

private meta def haveHTac (hStx : Term) : MetaM (TSyntax `tactic) :=
  `(tactic| (
    have := ($hStx).hS_id; have := ($hStx).hS_recv; have := ($hStx).hS_opk
    have := ($hStx).hS_noopk; have := ($hStx).hS_sopk; have := ($hStx).hS_snoopk
    have := ($hStx).hnIO_18))

private meta def closeFits (H : Lean.Expr) (g : MVarId) : TermElabM Unit := do
  let g ← clearSokHyps g
  let hStx ← Term.exprToSyntax H
  let hTac ← haveHTac hStx
  if ← tryTac g (← `(tactic| exact ($hStx).fits_const (by decide))) then return
  if ← tryTac g (← `(tactic| exact ($hStx).fits_linear (by
    $hTac; (try simp only [Nat.min_le_left, Nat.min_le_right]); omega))) then return
  fail g m!"could not close Fits goal:\n{← g.getType}"

private meta def closePureOpLin (H : Lean.Expr) (g : MVarId) : TermElabM Unit := do
  let g ← clearSokHyps g
  let hTac ← haveHTac (← Term.exprToSyntax H)
  if ← tryTac g (← `(tactic| (
    $hTac; dsimp only [e2ePureOpLinOk]
    all_goals (try simp only [e2ePureHooksG_eq_fast, outerPureHooks_eq_fast])
    all_goals (try e2e_dsimp_shapes1)
    all_goals (try simp only [e2ePureHooksG_eq_fast, outerPureHooks_eq_fast])
    all_goals (try e2e_dsimp_sh2_core)
    all_goals (try e2e_pnat_simp)
    all_goals (try simp only [_root_.ReductionDsl.Ty.ioCoef, _root_.ReductionDsl.atomicIoCoef,
      _root_.ReductionDsl.AtomicPureOp.cost, _root_.ReductionDsl.AtomicSort.ioCap,
      bits_32, bits_64, bits_96, bits_128, bits_160, bits_192, bits_256,
      bits_1536, bits_1568, bits_3168, SignalPqxdh.F_X25519,
      SignalPqxdh.Setup.N_send_tot, SignalPqxdh.Setup.N_recv_tot,
      SignalPqxdh.Setup.N_spk_tot, SignalPqxdh.Setup.N_opk_tot, SignalPqxdh.Setup.N_no_opk_tot,
      List.length_nil, List.length_cons, List.length_replicate, Nat.zero_le, true_and, and_true])
    all_goals (try (repeat' fast_shp_step))
    all_goals (first | exact trivial | omega | ((try dsimp only [Shp.zero, e2eCryptoOpShp]); e2e_lin_tail))))) then return
  fail g m!"could not close e2ePureOpLinOk goal:\n{← g.getType}"

private meta structure SokCtx where
  H : Lean.Expr
  MP : Lean.Expr
  hcap8ℓ : Option Lean.Expr
  hcapFit : Option Lean.Expr
  varHyps : Array (Lean.Expr × Lean.Expr × Lean.Expr)
  sokHyps : Array (Lean.Expr × Lean.Expr × Lean.Expr)
  hintMap : Std.HashMap Name (Array AbstractMVarsResult)

private meta def extractHintHead (hint : Lean.Expr) : MetaM (Option Name) := do
  let rec stripForall : Lean.Expr → Lean.Expr
    | .forallE _ _ b _ | .letE _ _ _ b _ => stripForall b
    | e => e
  let concl := stripForall (← inferType hint)
  if concl.isAppOf ``SOKPre && concl.getAppArgs.size ≥ 4 then
    let cbody := concl.getAppArgs[concl.getAppArgs.size - 2]!
    let cinner :=
      if cbody.isAppOf ``liftSessionComp && cbody.getAppArgs.size ≥ 1 then
        let cc := cbody.getAppArgs.back!
        if cc.isAppOf ``Comp.ret && cc.getAppArgs.size ≥ 1 then cc.getAppArgs.back! else cc
      else if cbody.isAppOf ``Comp.ret && cbody.getAppArgs.size ≥ 1 then
        let ce := cbody.getAppArgs.back!
        if ce.isAppOf ``liftE2EExpr && ce.getAppArgs.size ≥ 1 then ce.getAppArgs.back! else ce
      else cbody
    return cinner.getAppFn.constName?
  return none

private meta def collectSokCtx (g : MVarId) (hints : Array Lean.Expr) : MetaM SokCtx :=
  g.withContext do
    let mut H? : Option Lean.Expr := none
    let mut MP? : Option Lean.Expr := none
    let mut hcap8ℓ? : Option Lean.Expr := none
    let mut hcapFit? : Option Lean.Expr := none
    let mut varHyps : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
    let mut sokHyps : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
    for ldecl in ← getLCtx do
      if ldecl.isImplementationDetail then continue
      let ty ← instantiateMVars ldecl.type
      if ty.isAppOf ``PrefixHeadroom then H? := some ldecl.toExpr
      else if ty.isAppOf ``ModelPrimArgs then MP? := some ldecl.toExpr
      else if ty.isAppOf ``Fits && hcapFit?.isNone && ldecl.userName.toString.startsWith "hcap" then
        hcapFit? := some ldecl.toExpr
      else if ldecl.userName.toString == "hcap8ℓ" then hcap8ℓ? := some ldecl.toExpr
      else if ty.isAppOf ``SOKPre && ty.getAppArgs.size ≥ 4 then
        let a := ty.getAppArgs; sokHyps := sokHyps.push (a[a.size - 2]!, a[a.size - 1]!, ldecl.toExpr)
      else if ty.isAppOfArity ``Eq 3 && ty.getAppArgs[1]!.isAppOf ``AEnv.get then
        let ga := ty.getAppArgs[1]!.getAppArgs
        if ga.size ≥ 5 && ga[4]!.isAppOf ``liftVar && ga[4]!.getAppArgs.size ≥ 5 then
          varHyps := varHyps.push (ga[4]!.getAppArgs[4]!, ty.getAppArgs[2]!, ldecl.toExpr)
    let some H := H? | fail g "no PrefixHeadroom hypothesis in context"
    let some MP := MP? | fail g "no ModelPrimArgs hypothesis in context"
    let mut hintMap : Std.HashMap Name (Array AbstractMVarsResult) := {}
    for hint in hints do
      if let some nm ← extractHintHead hint then
        hintMap := hintMap.insert nm ((hintMap.getD nm #[]).push (← abstractMVars hint))
    return { H, MP, hcap8ℓ := hcap8ℓ?, hcapFit := hcapFit?, varHyps, sokHyps, hintMap }

private meta def parseSOKGoal (g : MVarId) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let ty ← goalTy g
  unless ty.isAppOf ``SOKPre && ty.getAppArgs.size ≥ 4 do fail g m!"expected SOKPre goal, got:\n{ty}"
  let a := ty.getAppArgs; let n := a.size
  return (a[n - 3]!, a[n - 2]!, a[n - 1]!)

private meta partial def isSynthShp (u : Lean.Expr) : MetaM Bool := do
  let u ← stripWrap u
  if u.isMVar then return true
  if u.isAppOfArity ``Prod.mk 4 then
    if ← isSynthShp u.getAppArgs[2]! then return ← isSynthShp u.getAppArgs[3]!
    return false
  return false

private meta partial def unifySynthShp (U sv : Lean.Expr) : MetaM Bool := do
  let U ← stripWrap U
  if U.isMVar then return ← isDefEq U sv
  if U.isAppOfArity ``Prod.mk 4 then
    if let some (s1, s2) ← splitPairShp? sv then
      if ← unifySynthShp U.getAppArgs[2]! s1 then return ← unifySynthShp U.getAppArgs[3]! s2
      return false
  withReducible (isDefEq U sv)

private meta def applySokLem (ctx : SokCtx) (g : MVarId) (nm : Name) : MetaM (List MVarId) := do
  let gs ← applyConst g nm
  let tryAssign (sg : MVarId) (sty e : Lean.Expr) : MetaM Bool := do
    if ← withReducible (isDefEq sty (← inferType e)) then sg.assign e; return true else return false
  let mut rem : List MVarId := []
  for sg in gs do
    if ← sg.isAssigned then continue
    let sty ← goalTy sg
    let mut done := false
    if !(sty.isAppOf ``SOKPre || sty.isAppOf ``Shp.Le || sty.isAppOf ``e2ePureOpLinOk) then
      if sty.isAppOf ``PrefixHeadroom then done ← tryAssign sg sty ctx.H
      else if sty.isAppOf ``ModelPrimArgs then done ← tryAssign sg sty ctx.MP
      else if sty.isAppOf ``Fits then
        if let some hf := ctx.hcapFit then done ← tryAssign sg sty hf
      else if sty.isAppOf ``LE.le then
        if let some h8 := ctx.hcap8ℓ then done ← tryAssign sg sty h8
        if !done then done ← tryAssign sg sty (← mkAppM ``PrefixHeadroom.hw64 #[ctx.H])
        if !done then done ← tryAssign sg sty (← mkAppM ``PrefixHeadroom.hw192 #[ctx.H])
      else if sty.isForall then done ← tryAssign sg sty (← mkAppM ``PrefixHeadroom.hPt512 #[ctx.H])
    if !done then rem := rem ++ [sg]
  rem.filterM (fun sg => do return !(← sg.isAssigned))

private meta def normalizeInner (ctx : SokCtx) (inner : Lean.Expr) : MetaM (Lean.Expr × Bool) := do
  let mut cur := inner
  let mut changed := false
  for _ in [:200] do
    if let some hname := cur.getAppFn.constName? then
      if ctx.hintMap.contains hname then break
    if cur.isHeadBetaTarget then cur := cur.headBeta; changed := true
    else if cur.isLet then cur := cur.letBody!.instantiate1 cur.letValue!; changed := true
    else if let .proj ``E2EPqxdhHooks idx s := cur.getAppFn then
      let mut s' := s
      for _ in [:6] do if let some sn ← unfoldDslHead? s' then s' := sn else break
      if let some projVal ← reduceProj? (.proj ``E2EPqxdhHooks idx s') then
        cur := (mkAppN projVal cur.getAppArgs).headBeta; changed := true
      else break
    else if let some next ← unfoldDslHead? cur then cur := next; changed := true
    else break
  return (cur, changed)

private meta def replaceGoalBody (g : MVarId) (body' : Lean.Expr) : MetaM MVarId := do
  let ty ← goalTy g; let a := ty.getAppArgs
  g.change (mkAppN ty.getAppFn (a.set! (a.size - 2) body')) (checkDefEq := false)

private meta def setLastArg (e x : Lean.Expr) : Lean.Expr :=
  let a := e.getAppArgs; mkAppN e.getAppFn (a.set! (a.size - 1) x)

private meta partial def walkSOK (ctx : SokCtx) (g0 : MVarId) (depth : Nat := 0) :
    TermElabM Unit := do
  let mut g := g0
  for _ in [:200] do
    if depth > 80 then let (_, b, _) ← parseSOKGoal g; fail g m!"recursion depth exceeded at:\n{b}"
    let nextTail? : Option MVarId ← g.withContext do
      let (ε, body, U) ← parseSOKGoal g
      let U ← instantiateMVars U
      let isSynth ← isSynthShp U
      for (hb, hs, hf) in ctx.sokHyps do
        if (← withReducible (isDefEq hb body)) then
          if isSynth then
            if ← unifySynthShp U hs then g.assign hf; return none
          else if ← withSpeculative (do
              if ← withReducible (isDefEq (← inferType hf) (← instantiateMVars (← g.getType))) then
                g.assign hf; return
              let gLe :: gPf :: _ ← applyConst g ``sokPre_mono | throwError "mono failed"
              if !(← isDefEq (← gPf.getType) (← inferType hf)) then throwError "hyp mismatch"
              gPf.assign hf; closeShpLe gLe) then
            return none
      let (isSess, inner0) :=
        match body.getAppFnArgs with
        | (``liftSessionComp, args) =>
            if args.size ≥ 1 then
              let c := args.back!
              if c.isAppOf ``Comp.ret && c.getAppArgs.size ≥ 1 then (false, c.getAppArgs.back!) else (true, c)
            else (false, body)
        | (``Comp.ret, rargs) =>
            if rargs.size ≥ 1 && rargs.back!.isAppOf ``liftE2EExpr && rargs.back!.getAppArgs.size ≥ 1 then
              (false, rargs.back!.getAppArgs.back!)
            else (false, body)
        | _ => (false, body)
      let (inner, changed) ← normalizeInner ctx inner0
      let mut gCur := g
      if changed then
        let body' :=
          if isSess then setLastArg body inner
          else if body.isAppOf ``liftSessionComp || body.isAppOf ``Comp.ret then
            setLastArg body (setLastArg body.getAppArgs.back! inner)
          else body
        gCur ← replaceGoalBody g body'
      let (isSess, inner) :=
        if isSess && inner.isAppOf ``Comp.ret && inner.getAppArgs.size ≥ 1 then
          (false, inner.getAppArgs.back!)
        else (isSess, inner)
      let (inner, changed2) ← normalizeInner ctx inner
      let (_, body2, _) ← parseSOKGoal gCur
      if !isSess && body2.isAppOf ``liftSessionComp then
        let a := (← goalTy gCur).getAppArgs
        let liftedE ← mkAppOptM ``liftE2EExpr #[none, some a[0]!, none, none, none, none, none, none, none, some inner]
        let iface ← mkAppM ``e2eSessionTargetIface #[a[3]!, a[0]!]
        let body' ← mkAppOptM ``Comp.ret #[none, none, none, none, some iface, none, none, some liftedE]
        return some (← replaceGoalBody gCur body')
      else if changed2 && body2.isAppOf ``liftSessionComp then
        gCur ← replaceGoalBody gCur (setLastArg body2 (setLastArg body2.getAppArgs.back! inner))
      if let some hname := inner.getAppFn.constName? then
        for hintAm in ctx.hintMap.getD hname #[] do
          if ← withSpeculative (do
              let (_, _, hint) ← openAbstractMVarsResult hintAm
              let (rem, gLe?) ← applyMaybeMono gCur hint isSynth
              let subgoals := match gLe? with | some gLe => rem ++ [gLe] | none => rem
              let mut sokSgs : Array MVarId := #[]
              let mut eqSgs : Array MVarId := #[]
              let mut shpSgs : Array MVarId := #[]
              let mut sideSgs : Array MVarId := #[]
              for sg in subgoals do
                let sty ← goalTy sg
                if sty.isAppOf ``SOKPre then sokSgs := sokSgs.push sg
                else if sty.isAppOfArity ``Eq 3 && sty.getAppArgs[1]!.isAppOf ``AEnv.get then
                  eqSgs := eqSgs.push sg
                else if sty.isAppOf ``Shp.Le then shpSgs := shpSgs.push sg
                else sideSgs := sideSgs.push sg
              for sg in eqSgs do
                if ← sg.isAssigned then continue
                let sty ← goalTy sg
                let ga := sty.getAppArgs[1]!.getAppArgs
                let mut closed := false
                if ga.size ≥ 5 && ga[4]!.isAppOf ``liftVar && ga[4]!.getAppArgs.size ≥ 5 then
                  if let some (sv, heq) ← lookupVarShp ga[3]! ga[4]!.getAppArgs[4]! ctx.varHyps then
                    if ← withReducible (isDefEq sty.getAppArgs[2]! sv) then sg.assign heq; closed := true
                if !closed then
                  unless ← tryTac (← clearSokHyps sg) (← `(tactic| (
                      dsimp only [liftVar_zero, liftVar_succ, aenv_get_zero, aenv_get_succ]
                      first | rfl | assumption))) do fail sg m!"unclosed hint var eq goal:\n{sty}"
              for sg in sokSgs do walkSOK ctx sg (depth + 1)
              for sg in shpSgs do if !(← sg.isAssigned) then closeShpLe sg
              for sg in sideSgs do
                if ← sg.isAssigned then continue
                let sty ← goalTy sg
                if sty.isAppOf ``Shp.Le then closeShpLe sg
                else if sty.isAppOf ``Fits then closeFits ctx.H sg
                else unless ← tryTac (← clearSokHyps sg) (← `(tactic| first
                    | omega | (simp only [Nat.min_le_left, Nat.min_le_right]; omega) | assumption | rfl)) do
                  fail sg m!"unclosed hint side goal:\n{sty}") then
            return none
      if isSess && inner.isAppOf ``Comp.bind then
        let gs ← applyConst gCur ``sokPre_sess_bind; walkSOK ctx gs[0]! (depth + 1); return some gs[1]!
      else if !isSess && inner.isAppOf ``_root_.ReductionDsl.Expr.letE then
        let gs ← applyConst gCur ``sokPre_e2e_letE; walkSOK ctx gs[0]! (depth + 1); return some gs[1]!
      else if isSess then walkSessComp ctx gCur ε inner U isSynth depth; return none
      else walkE2EExpr ctx gCur ε inner U isSynth depth; return none
    if let some gNext := nextTail? then g := gNext else return

where
  closeBound (g : MVarId) (isSynth : Bool) (msg : String) : TermElabM Unit := do
    if isSynth then let _ ← tryTac g (← `(tactic| exact Nat.le_refl _))
    else unless ← tryTac (← clearSokHyps g) (← `(tactic| omega)) do fail g msg

  applySokMaybeMono (ctx : SokCtx) (g : MVarId) (nm : Name) (isSynth : Bool) :
      MetaM (List MVarId × Option MVarId) := do
    if isSynth then return (← applySokLem ctx g nm, none)
    let mgs ← applyConst g ``sokPre_mono; return (← applySokLem ctx mgs[1]! nm, some mgs[0]!)

  walkBranch (ctx : SokCtx) (g : MVarId) (nm : Name) (isSynth : Bool) (depth : Nat) : TermElabM Unit := do
    let gs ← applyConst g nm; walkSOK ctx gs[0]! (depth + 1)
    walkBranchPair ctx gs[1]! gs[2]! isSynth (depth + 1)

  walkCurveOp (ctx : SokCtx) (g : MVarId) (cc : Lean.Expr) (depth : Nat) : TermElabM Unit := do
    walkSOK ctx (← applySOK g (← mkCapLem ctx g ``sokPre_e2e_curveOp #[cc]))[0]! (depth + 1)

  walkCryptoOp (ctx : SokCtx) (g : MVarId) (c : Lean.Expr) (depth : Nat) : TermElabM Unit := do
    let gs ← applySOK g (← mkCapLem ctx g ``sokPre_e2e_cryptoOp #[c])
    walkSOK ctx gs[0]! (depth + 1); closeShpLe gs[1]!

  walkSessComp (ctx : SokCtx) (g : MVarId) (_ε c _U : Lean.Expr) (isSynth : Bool) (depth : Nat) :
      TermElabM Unit := do
    match c.getAppFnArgs with
    | (``Comp.ret, _) => walkSOK ctx g (depth + 1)
    | (``Comp.bind, _) =>
        let gs ← applyConst g ``sokPre_sess_bind
        walkSOK ctx gs[0]! (depth + 1); walkSOK ctx gs[1]! (depth + 1)
    | (``Comp.ite, _) | (``Comp.caseOpt, _) | (``Comp.caseSum, _) =>
        let nm := match c.getAppFn.constName! with
          | ``Comp.ite => ``sokPre_sess_ite | ``Comp.caseOpt => ``sokPre_sess_caseOpt
          | _ => ``sokPre_sess_caseSum
        walkBranch ctx g nm isSynth depth
    | (``Comp.findM, _) =>
        let gs ← applyConst g ``sokPre_sess_findM
        closeFits ctx.H gs[0]!; walkSOK ctx gs[1]! (depth + 1); walkSOK ctx gs[2]! (depth + 1); closeShpLe gs[3]!
    | (``Comp.anyM, _) =>
        let gs ← applyConst g ``sokPre_sess_anyM
        closeFits ctx.H gs[0]!; walkSOK ctx gs[1]! (depth + 1); walkSOK ctx gs[2]! (depth + 1)
    | (``Comp.sample, args) =>
        match (← whnfR args[args.size - 2]!).getAppFnArgs with
        | (``_root_.ReductionDsl.UniformSamplerTag.bool, _) => finishLem ctx g ``sokPre_sess_sample_bool isSynth
        | (``_root_.ReductionDsl.UniformSamplerTag.base, _) => finishLem ctx g ``sokPre_sess_sample_bv256 isSynth
        | _ => fail g m!"unsupported sample tag:\n{args[args.size - 2]!}"
    | (``forwardExtSmC, _) =>
        let (gs, gLe?) ← applySokMaybeMono ctx g ``sokPre_forwardExtSmC isSynth
        walkSOK ctx gs[0]! (depth + 1); if let some gLe := gLe? then closeShpLe gLe
    | (``sBytes32C, _) | (``sRandom64C, _) | (``sDrKey96C, _) | (``sKemKeyGenC, _) =>
        let nm := match c.getAppFn.constName! with
          | ``sBytes32C => ``sokPre_sBytes32C | ``sRandom64C => ``sokPre_sRandom64C
          | ``sDrKey96C => ``sokPre_sDrKey96C | _ => ``sokPre_sKemKeyGenC
        finishLem ctx g nm isSynth
    | _ => fail g m!"unsupported Comp node:\n{c}"

  walkE2EExpr (ctx : SokCtx) (g : MVarId) (ε e U : Lean.Expr) (isSynth : Bool) (depth : Nat) :
      TermElabM Unit := do
    match e.getAppFnArgs with
    | (``Expr.var, #[_, _, _, _, v]) =>
        let some (sv, heq) ← lookupVarShp ε v ctx.varHyps | fail g m!"cannot look up var {v} in {ε}"
        if isSynth then
          unless ← unifySynthShp U sv do fail g m!"var synth assign failed: {U} vs {sv}"
          (← applyConst g ``sokPre_e2e_var_eq)[0]!.assign heq
        else
          let gLe :: gV :: _ ← applyConst g ``sokPre_mono | fail g "sokPre_mono failed"
          let gEq :: _ ← applyConst gV ``sokPre_e2e_var_eq | fail gV "sokPre_e2e_var_eq failed"
          let _ ← isDefEq (← gEq.getType) (← inferType heq); gEq.assign heq; closeShpLe gLe
    | (``Expr.unit, _) | (``Expr.bool, _) | (``Expr.none, _) =>
        let nm := match e.getAppFn.constName! with
          | ``Expr.unit => ``sokPre_e2e_unit | ``Expr.bool => ``sokPre_e2e_bool | _ => ``sokPre_e2e_none
        unless (← applyConst g nm).isEmpty do fail g m!"{nm} failed"
    | (``Expr.nil, _) =>
        let _ ← applyConst g (if isSynth || U.hasExprMVar then ``sokPre_e2e_nil_zero else ``sokPre_e2e_nil)
    | (``Expr.nat, _) =>
        let gs ← applyConst g ``sokPre_e2e_nat
        closeFits ctx.H gs[0]!; closeBound gs[1]! isSynth "nat bound failed"
    | (``Expr.fst, _) | (``Expr.snd, _) => walkProj ctx g ε e U isSynth depth
    | (``Expr.pair, _) =>
        let gs ← applyConst (← ensurePairTarget g U isSynth) ``sokPre_e2e_pair
        walkSOK ctx gs[0]! (depth + 1); walkSOK ctx gs[1]! (depth + 1)
    | (``Expr.some, _) | (``Expr.not, _) | (``Expr.len, _) =>
        let nm := match e.getAppFn.constName! with
          | ``Expr.some => ``sokPre_e2e_some | ``Expr.not => ``sokPre_e2e_not | _ => ``sokPre_e2e_len
        walkSOK ctx (← applyConst g nm)[0]! (depth + 1)
    | (``Expr.inl, _) | (``Expr.inr, _) =>
        let nm := if e.isAppOf ``Expr.inl then ``sokPre_e2e_inl else ``sokPre_e2e_inr
        for sg in ← applyConst (← ensurePairTarget g U isSynth) nm do
          if (← goalTy sg).isAppOf ``SOKPre then walkSOK ctx sg (depth + 1)
    | (``Expr.and, _) | (``Expr.eqN, _) | (``_root_.ReductionDsl.Expr.lt, _)
    | (``_root_.ReductionDsl.Expr.letE, _) | (``orE, _) | (``Expr.tget, _) =>
        let nm := match e.getAppFn.constName! with
          | ``Expr.and => ``sokPre_e2e_and | ``Expr.eqN => ``sokPre_e2e_eqN
          | ``_root_.ReductionDsl.Expr.lt => ``sokPre_e2e_lt
          | ``_root_.ReductionDsl.Expr.letE => ``sokPre_e2e_letE | ``orE => ``sokPre_e2e_or | _ => ``sokPre_e2e_tget
        let gs ← applyConst g nm; walkSOK ctx gs[0]! (depth + 1); walkSOK ctx gs[1]! (depth + 1)
    | (``Expr.add, _) =>
        let gs ← applyConst g ``sokPre_e2e_add
        walkSOK ctx gs[1]! (depth + 1); walkSOK ctx gs[2]! (depth + 1)
        closeFits ctx.H gs[0]!; closeBound gs[3]! isSynth "add bound failed"
    | (``Expr.sub, _) =>
        let gs ← applyConst g ``sokPre_e2e_sub
        walkSOK ctx gs[0]! (depth + 1); walkSOK ctx gs[1]! (depth + 1)
        closeBound gs[2]! isSynth "sub bound failed"
    | (``Expr.appendL, _) =>
        let gs ← applyConst (← ensurePairTarget g U isSynth) ``sokPre_e2e_appendL
        walkSOK ctx gs[2]! (depth + 1); walkSOK ctx gs[3]! (depth + 1); closeFits ctx.H gs[0]!
        closeBound gs[1]! false "appendL length bound failed"; closeShpLe gs[4]!; closeShpLe gs[5]!
    | (``Expr.ite, _) | (``Expr.caseOpt, _) | (``Expr.caseSum, _) =>
        let nm := match e.getAppFn.constName! with
          | ``Expr.ite => ``sokPre_e2e_ite | ``Expr.caseOpt => ``sokPre_e2e_caseOpt | _ => ``sokPre_e2e_caseSum
        walkBranch ctx g nm isSynth depth
    | (``Expr.findB, _) | (``Expr.anyB, _) =>
        let isF := e.isAppOf ``Expr.findB
        let gs ← applyConst g (if isF then ``sokPre_e2e_findB else ``sokPre_e2e_anyB)
        closeFits ctx.H gs[0]!; walkSOK ctx gs[1]! (depth + 1); walkSOK ctx gs[2]! (depth + 1)
        if isF then closeShpLe gs[3]!
    | (``Expr.mapB, _) =>
        let gs ← applyConst (← ensurePairTarget g U isSynth) ``sokPre_e2e_mapB
        closeFits ctx.H gs[0]!; walkSOK ctx gs[1]! (depth + 1); walkSOK ctx gs[2]! (depth + 1); closeShpLe gs[3]!
    | (``Expr.foldrB, _) =>
        let (gs, gLe?) ← applySokMaybeMono ctx g ``sokPre_filterFoldrB' isSynth
        unless ← tryTac gs[0]! (← `(tactic| rfl)) do fail gs[0]! "filterFoldrB qfl failed"
        unless ← tryTac gs[1]! (← `(tactic| rfl)) do fail gs[1]! "filterFoldrB qfc failed"
        closeFits ctx.H gs[2]!; walkSOK ctx gs[3]! (depth + 1)
        let (_, gCond) ← gs[4]!.introN 2; walkSOK ctx gCond (depth + 1)
        if let some gLe := gLe? then closeShpLe gLe
    | (``Expr.cons, _) =>
        let gs ← applyConst (← ensurePairTarget g U isSynth) ``sokPre_e2e_cons
        walkSOK ctx gs[3]! (depth + 1); closeFits ctx.H gs[0]!
        closeBound gs[1]! isSynth "cons length bound failed"
        walkSOK ctx gs[2]! (depth + 1); closeShpLe gs[4]!
    | (``listGetOptE, _) =>
        let (gs, gLe?) ← applySokMaybeMono ctx g ``sokPre_listGetOptE isSynth
        walkSOK ctx gs[1]! (depth + 1); walkSOK ctx gs[2]! (depth + 1); closeFits ctx.H gs[0]!
        if let some gLe := gLe? then closeShpLe gLe
    | (``listSetE, _) =>
        let (gs, gLe?) ← applySokMaybeMono ctx g ``sokPre_listSetE isSynth
        walkSOK ctx gs[1]! (depth + 1); walkSOK ctx gs[2]! (depth + 1); walkSOK ctx gs[3]! (depth + 1)
        closeFits ctx.H gs[0]!; if let some gLe := gLe? then closeShpLe gLe
    | (``listSnocE, _) =>
        let gs ← applyConst (← ensurePairTarget g U isSynth) ``sokPre_listSnocE
        walkSOK ctx gs[3]! (depth + 1); walkSOK ctx gs[4]! (depth + 1)
        closeFits ctx.H gs[0]!; closeFits ctx.H gs[1]!; closeBound gs[2]! isSynth "listSnocE length bound failed"
    | (``corrTblE, _) =>
        let gs ← applySokLem ctx g ``sokPre_corrTblE
        unless ← tryTac gs[0]! (← `(tactic| rfl)) do fail gs[0]! "corrTblE qFree failed"
        closeFits ctx.H gs[1]!; walkSOK ctx gs[2]! (depth + 1)
    | (``e2ePureOp, pargs) => walkPureOp ctx g (← whnfR pargs[pargs.size - 2]!) U isSynth depth
    | (``e2eCurveOp, pargs) => walkCurveOp ctx g (← whnfR pargs[pargs.size - 2]!) depth
    | (``e2eCryptoOp, pargs) => walkCryptoOp ctx g (← whnfR pargs[pargs.size - 2]!) depth
    | (``Expr.op, #[_, _, _, o, _]) =>
        match (← whnfR o).getAppFnArgs with
        | (``Sum.inl, #[_, _, p]) => walkPureOp ctx g (← whnfR p) U isSynth depth
        | (``Sum.inr, #[_, _, inner]) =>
            match (← whnfR inner).getAppFnArgs with
            | (``Sum.inl, #[_, _, cc]) => walkCurveOp ctx g cc depth
            | (``Sum.inr, #[_, _, c]) => walkCryptoOp ctx g c depth
            | _ => fail g m!"unknown op {o}"
        | _ => fail g m!"unknown op {o}"
    | _ => fail g m!"unsupported E2E Expr node:\n{e}\ntarget:\n{U}"

  mkCapLem (ctx : SokCtx) (g : MVarId) (nm : Name) (extra : Array Lean.Expr) : MetaM Lean.Expr := do
    let some h8 := ctx.hcap8ℓ | fail g "no hcap8ℓ hypothesis in context"
    let some hf := ctx.hcapFit | fail g "no hcapFit hypothesis in context"
    let vals := #[ctx.MP, ctx.H, h8, hf] ++ extra
    let mut e ← mkConstWithFreshMVarLevels nm
    let mut ty ← inferType e
    let mut instMVs : Array Lean.Expr := #[]
    let mut i := 0
    while i < vals.size do
      let .forallE _ d b bi ← whnfD ty | fail g m!"mkCapLem arity mismatch on {nm}"
      let arg ← if bi.isExplicit then
        let v := vals[i]!; i := i + 1
        unless ← isDefEq d (← inferType v) do fail g m!"mkCapLem mismatch on {nm}"
        pure v
      else
        let mv ← mkFreshExprMVar d
        if bi.isInstImplicit then instMVs := instMVs.push mv
        pure mv
      e := mkApp e arg; ty := b.instantiate1 arg
    for mv in instMVs do
      if !(← mv.mvarId!.isAssigned) then
        if let some inst ← synthInstance? (← instantiateMVars (← inferType mv)) then
          let _ ← isDefEq mv inst
    return e

  applyMaybeMono (g : MVarId) (lem : Lean.Expr) (isSynth : Bool) : MetaM (List MVarId × Option MVarId) := do
    if isSynth then return (← applySOK g lem, none)
    let mgs ← applyConst g ``sokPre_mono; return (← applySOK mgs[1]! lem, some mgs[0]!)

  walkBranchPair (ctx : SokCtx) (g1 g2 : MVarId) (isSynth : Bool) (depth : Nat) : TermElabM Unit := do
    if !isSynth then walkSOK ctx g1 depth; walkSOK ctx g2 depth; return
    if ← withSpeculative (do walkSOK ctx g1 depth; walkSOK ctx g2 depth) then return
    walkSOK ctx g2 depth; walkSOK ctx g1 depth

  ensurePairTarget (g : MVarId) (U : Lean.Expr) (isSynth : Bool) : MetaM MVarId := do
    if isSynth then return g
    let some (u1, u2) ← splitPairShp? U | return g
    let ty ← goalTy g; let a := ty.getAppArgs
    g.change (mkAppN ty.getAppFn (a.set! (a.size - 1) (← mkAppM ``Prod.mk #[u1, u2]))) (checkDefEq := false)

  closeParamSide (ctx : SokCtx) (sg : MVarId) (label : String) : TermElabM Unit := do
    let sg ← clearSokHyps sg
    let hTac ← haveHTac (← Term.exprToSyntax ctx.H)
    unless ← tryTac sg (← `(tactic| (
      try dsimp only [wireTightShp, wireTightBaseShp, e2eCryptoOpShp, liftTy, liftSort,
        PB, PU32, FinT, SignalPqxdh.F_X25519,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PB,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.PU32,
        Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.FinT]
      try e2e_pnat_simp
      try simp only [pnat_add_val, pnat1_val, List.length_nil, List.length_cons,
        List.length_replicate, Nat.div_div_eq_div_mul, Nat.reduceMul]
      first | omega | decide | (elim_large_divs; omega) | ($hTac; omega)))) do
      fail sg m!"{label} side goal failed:\n{← sg.getType}"

  walkPureOp (ctx : SokCtx) (g : MVarId) (op _U : Lean.Expr) (isSynth : Bool) (depth : Nat) :
      TermElabM Unit := do
    let runParam (nm : Name) (extra : Array Lean.Expr) (nSide : Nat) (useMono : Bool) : TermElabM Unit := do
      let lem ← mkCapLem ctx g nm extra
      let (gs, gLe?) ← if useMono then applyMaybeMono g lem isSynth else pure (← applySOK g lem, none)
      walkSOK ctx gs[nSide]! (depth + 1)
      for i in [:nSide] do closeParamSide ctx gs[i]! nm.toString
      if let some gLe := gLe? then closeShpLe gLe
    match op.getAppFnArgs with
    | (``E2EPureOp.pbytesEq, #[m, k]) => runParam ``sokPre_e2e_pbytesEq #[m, k] 4 false
    | (``E2EPureOp.finVal, #[N]) => runParam ``sokPre_e2e_finVal #[N] 2 true
    | (``E2EPureOp.pu32Eq, #[]) => runParam ``sokPre_e2e_pu32Eq #[] 2 false
    | (``E2EPureOp.pbytesLen, #[m]) => runParam ``sokPre_e2e_pbytesLen #[m] 2 true
    | (``E2EPureOp.u32Lit, #[v]) => runParam ``sokPre_e2e_u32Lit #[v] 0 true
    | (``E2EPureOp.u32OfNat, #[]) => runParam ``sokPre_e2e_u32OfNat #[] 1 true
    | (``E2EPureOp.pu32OfNat, #[]) => runParam ``sokPre_e2e_pu32OfNat #[] 1 true
    | (``E2EPureOp.pbytesLit, #[m, bs]) => runParam ``sokPre_e2e_pbytesLit #[m, bs] 2 true
    | (``E2EPureOp.pbytesCat, #[m, k]) => runParam ``sokPre_e2e_pbytesCat #[m, k] 7 true
    | (``E2EPureOp.pbytesWiden, #[m, k]) => runParam ``sokPre_e2e_pbytesWiden #[m, k] 4 true
    | (``E2EPureOp.pbytesCons, #[tag, k]) => runParam ``sokPre_e2e_pbytesCons #[tag, k] 4 true
    | (``E2EPureOp.parsePreKeyWire, #[]) | (``E2EPureOp.wireInnerBytes, #[])
    | (``E2EPureOp.splitWhisperWire, #[]) | (``E2EPureOp.partneredInnerBytes, #[])
    | (``E2EPureOp.checkShortCiphertext, #[]) =>
        let nm := match op.getAppFn.constName! with
          | ``E2EPureOp.parsePreKeyWire => ``sokPre_e2e_parsePreKeyWire
          | ``E2EPureOp.wireInnerBytes => ``sokPre_e2e_wireInnerBytes
          | ``E2EPureOp.splitWhisperWire => ``sokPre_e2e_splitWhisperWire
          | ``E2EPureOp.partneredInnerBytes => ``sokPre_e2e_partneredInnerBytes
          | _ => ``sokPre_e2e_checkShortCiphertext
        runParam nm #[] 0 true
    | _ =>
        let gs ← applySOK g (← mkCapLem ctx g ``sokPre_e2e_pureOp #[op])
        walkSOK ctx gs[0]! (depth + 1); closePureOpLin ctx.H gs[1]!; closeShpLe gs[2]!

  walkProj (ctx : SokCtx) (g : MVarId) (_ε e U : Lean.Expr) (isSynth : Bool) (depth : Nat) :
      TermElabM Unit := do
    let mut steps : Array (Bool × Lean.Expr × Lean.Expr) := #[]
    let mut cur := e; let mut first := true
    for _ in [:64] do
      let (cur', _) ← if first then pure (cur, false) else normalizeInner ctx cur
      first := false
      match cur'.getAppFnArgs with
      | (``Expr.fst, a) => if a.size ≥ 6 then steps := steps.push (true, a[3]!, a[4]!); cur := a[5]! else break
      | (``Expr.snd, a) => if a.size ≥ 6 then steps := steps.push (false, a[3]!, a[4]!); cur := a[5]! else break
      | _ => cur := cur'; break
    let ty ← goalTy g; let args := ty.getAppArgs; let pt := args[0]!; let n := args.size
    let (_, baseA, baseB) := steps.back!
    let liftBaseTy ← mkAppOptM ``liftTy #[none, some pt, some (← mkAppM ``Ty.prod #[baseA, baseB])]
    let sxMVar ← mkFreshExprMVar (← mkAppM ``Shp #[liftBaseTy])
    let iface ← mkAppM ``e2eSessionTargetIface #[args[3]!, pt]
    let liftedCur ← mkAppOptM ``liftE2EExpr #[none, some pt, none, none, none, none, none, none, none, some cur]
    let xBody ← mkAppOptM ``Comp.ret #[none, none, none, none, some iface, none, none, some liftedCur]
    let xGoal ← mkFreshExprMVar (mkAppN ty.getAppFn
      ((args.set! (n - 4) liftBaseTy).set! (n - 2) xBody |>.set! (n - 1) sxMVar))
    walkSOK ctx xGoal.mvarId! (depth + 1)
    let mut curPf := xGoal; let mut curShp ← instantiateMVars sxMVar
    let e2eΓ? ← unliftCtx? args[7]!
    for (stepIsFst, aTy, bTy) in steps.reverse do
      let some (s1, s2) ← splitPairShp? curShp | fail g m!"cannot split pair shape:\n{curShp}"
      curPf ← mkAppOptM (if stepIsFst then ``sokPre_e2e_fst else ``sokPre_e2e_snd)
        #[none, none, none, some pt, none, none, none, e2eΓ?, some aTy, some bTy, none, none, some s1, some s2, some curPf]
      curShp := if stepIsFst then s1 else s2
    if isSynth then
      unless ← unifySynthShp U curShp do fail g m!"proj synth assign failed: {U} vs {curShp}"
      g.assign curPf
    else finishLeaf g curPf false

  finishLem (ctx : SokCtx) (g : MVarId) (nm : Name) (isSynth : Bool) : TermElabM Unit := do
    let (rem, gLe?) ← applySokMaybeMono ctx g nm isSynth
    unless rem.isEmpty do fail g m!"unclosed leaf {nm}"
    if let some gLe := gLe? then closeShpLe gLe

  finishLeaf (g : MVarId) (pf : Lean.Expr) (isSynth : Bool) : TermElabM Unit := do
    let pty ← inferType pf; let gty ← instantiateMVars (← g.getType)
    let ok ← if isSynth then isDefEq pty gty else withReducible (isDefEq pty gty)
    if ok then g.assign pf; return
    let gLe :: gPf :: _ ← applyConst g ``sokPre_mono | fail g "sokPre_mono failed"
    unless ← isDefEq (← gPf.getType) pty do fail g "finishLeaf type mismatch"
    gPf.assign pf; closeShpLe gLe

syntax "sok_walk" : tactic
syntax "sok_walk" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| sok_walk) => do let g ← getMainGoal; walkSOK (← collectSokCtx g #[]) g
  | `(tactic| sok_walk [$ts,*]) => do
      let g ← getMainGoal
      walkSOK (← collectSokCtx g (← ts.getElems.mapM (fun t => Elab.Term.elabTerm t none))) g

end SokWalkMeta

/-! ## §3. Unified Non-DR Prefix Subprogram `SOKPre` Closers -/

@[expose] def prefixRespShp (w ℓ qStart nIO capS : ℕ) (S : Setup) (Pt : Type) :
    Shp (e2eTargetGameCodec S ℓ Pt).R :=
  ((kiRespShp ℓ nIO Pt, prefixPauseShp qStart), extSmRShp w ℓ capS Pt)

section Subprogs
attribute [local irreducible] SOKPre

variable {S : Setup} {ℓ qep w n capS : ℕ} {b : QueryBudget} {qStart : ℕ} {qs : ℕ → ℕ}
  {Pt : Type} [BitCodec Pt] [Zero Pt]
  (MP : ModelPrimArgs ℓ Pt) (H : PrefixHeadroom S ℓ qep w n b qStart qs Pt)
  (hcap8ℓ : 18 * ℓ + 2 ^ 26 ≤ capS) (hcapFit : Fits w capS)
include MP H hcap8ℓ hcapFit

local notation "nIO" => sessionIOBound ℓ qep n
local notation "DrvS" u:arg => drvStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u
local notation "PreS" u:arg => prefixStepShp S ℓ Pt qStart (sessionIOBound ℓ qep n) u
local notation "UBnd" u:arg => u ≤ 2 * (b.q_total + qStart + ∑ i ∈ Finset.range qStart, qs i) + 2

section E2EHelpers

variable {Γ : List (Ty (e2eSig ℓ))} {ε : AEnv (liftCtx (Pt := Pt) Γ)}

local notation "B9" => 9 * sessionIOBound ℓ qep n + 2 ^ 17
local notation "Ex" t:arg => E2EExprS ℓ MP Γ t
local notation "LT" t:arg => liftTy (Pt := Pt) t
local notation "SokE" e:arg U:arg => SOKPre w ℓ capS MP H.hw0 ε (Comp.ret (liftE2EExpr (Pt := Pt) e)) U
local notation "SokC" c:arg U:arg => SOKPre w ℓ capS MP H.hw0 ε (liftSessionComp (Pt := Pt) c) U
local notation "WT" l:arg bC:arg t:arg => wireTightShp ℓ (2 ^ 32) l bC (liftTy (Pt := Pt) t)
local notation "WTB" bC:arg s:arg => wireTightBaseShp ℓ bC s
local notation "W17" t:arg => wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17) (liftTy (Pt := Pt) t)
local notation "WIO" t:arg => wireTightShp ℓ (2 ^ 32) 0 (sessionIOBound ℓ qep n) (liftTy (Pt := Pt) t)
local notation "StS" u:arg => stStepShp S ℓ (sessionIOBound ℓ qep n) u Pt
local notation "KiR" => kiRespShp ℓ (sessionIOBound ℓ qep n) Pt
local notation "StT" => e2eKeyIndStateTy ℓ S
local notation "DrvT" => e2eDrvStateTy S ℓ
local notation "FId" => FinT S.N_id
local notation "FRv" => FinT S.N_recv
local notation "FOp" => FinT S.N_opk
local notation "FNo" => FinT S.N_no_opk
local notation "Hk" => pqxdhHk ℓ MP
local notation "F32" => (32, 66)
local notation "B256" => (1, 256)
local notation "Id256" => ((2, 256), (2, 256))
local notation "cSmQT" => CryptoVerification.E2E.Costed.smQT
local notation "cKiQT" => CryptoVerification.E2E.Costed.keyIndQT S
local notation "cSidT" => CryptoVerification.E2E.Costed.sidT S
local notation "cIface" => CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ

local macro "walk_def" d:ident : tactic => do
  let h := Lean.mkIdent `H; let hn := Lean.mkIdent `hnIO18
  `(tactic| (have $hn := ($h).hnIO_18; unfold $d; sok_walk))

local macro "walk_def" d:ident "[" hs:ident,* "]" : tactic => do
  let mp := Lean.mkIdent `MP; let h := Lean.mkIdent `H; let h8 := Lean.mkIdent `hcap8ℓ
  let hf := Lean.mkIdent `hcapFit; let hn := Lean.mkIdent `hnIO18
  let args ← hs.getElems.mapM fun x => `($x $mp $h $h8 $hf)
  `(tactic| (have $hn := ($h).hnIO_18; unfold $d; sok_walk [$args,*]))

private theorem sokPre_bhE2EDrvInstCleanE {qSt u Sk nCorr : ℕ} {σE : Ex DrvT} {kE : Ex .nat}
    (hqSt : qSt ≤ qStart) (hSk : Sk ≤ qStart) (hnCorr : nCorr ≤ b.q_total)
    (hσ : SokE σE (DrvS u)) (hk : SokE kE Sk) :
    SokE (bhE2EDrvInstCleanE qSt nCorr σE kE) () := by walk_def bhE2EDrvInstCleanE

private theorem sokPre_hdrEqE {aE bE : Ex hdrT} (ha : SokE aE (W17 hdrT)) (hb : SokE bE (W17 hdrT)) :
    SokE (hdrEqE aE bE) () := by walk_def hdrEqE

private theorem sokPre_filterDeliverE {u : ℕ} {dE : Ex (e2eModelInstTy S ℓ)}
    {imE : Ex (e2eInstMetaTy S ℓ)} {pcE : Ex (.prod .bool (B 32))}
    (hd : SokE dE (instElStepShp S ℓ u Pt)) (him : SokE imE (W17 (e2eInstMetaTy S ℓ)))
    (hpc : SokE pcE ((), WTB nIO (.bytes 32))) :
    SokE (filterDeliverE dE imE pcE) (show Shp (.opt (LT cSmQT)) from WIO cSmQT) := by
  walk_def filterDeliverE [sokPre_hdrEqE]

private theorem sokPre_filterInjectE {u : ℕ} {dE : Ex (e2eModelInstTy S ℓ)}
    {imE : Ex (e2eInstMetaTy S ℓ)} {pcE : Ex (.prod .bool (B 32))}
    (hd : SokE dE (instElStepShp S ℓ u Pt)) (him : SokE imE (W17 (e2eInstMetaTy S ℓ)))
    (hpc : SokE pcE ((), WTB nIO (.bytes 32))) :
    SokE (filterInjectE dE imE pcE) (show Shp (.opt (LT cSmQT)) from WIO cSmQT) := by
  walk_def filterInjectE [sokPre_hdrEqE]

private theorem sokPre_filterSmQueryE {u : ℕ} {dE : Ex (e2eModelInstTy S ℓ)}
    {imE : Ex (e2eInstMetaTy S ℓ)} {sqE : Ex cSmQT}
    (hd : SokE dE (instElStepShp S ℓ u Pt)) (him : SokE imE (W17 (e2eInstMetaTy S ℓ)))
    (hsq : SokE sqE (WIO cSmQT)) :
    SokE (filterSmQueryE dE imE sqE) (show Shp (.opt (LT cSmQT)) from WIO cSmQT) := by
  walk_def filterSmQueryE [sokPre_filterDeliverE, sokPre_filterInjectE]

private theorem sokPre_kiQueryOkE {u nPrins nInst : ℕ} {σE : Ex DrvT} {kqE : Ex cKiQT}
    (hnPrins : nPrins ≤ b.q_total) (hnInst : nInst ≤ qStart)
    (hσ : SokE σE (DrvS u)) (hkq : SokE kqE (WIO cKiQT)) :
    SokE (kiQueryOkE nPrins nInst σE kqE) () := by walk_def kiQueryOkE

omit [Zero Pt] hcap8ℓ hcapFit in
private theorem sokPre_bhE2EMirrorE {u : ℕ} {σE : Ex DrvT} {kqE : Ex cKiQT} {krE : Ex keyIndRT} (hu : UBnd u)
    (hσ : SokE σE
      ((mirStepShp S ℓ nIO u Pt,
        (WT (2 * u) (2 ^ 17) (.list FId),
         ((WT (2 * u) (2 ^ 17) (.list (.prod FId FRv)), WT (2 * u) (2 ^ 17) (.list (.prod FId (.prod FRv FOp)))),
          ((min (qStart + 1) u, instElStepShp S ℓ u Pt),
           ((min (qStart + 1) u, W17 (e2eInstMetaTy S ℓ)), (StS (u + 1), ((), ())))))))))
    (hkq : SokE kqE (WIO cKiQT)) (hkr : SokE krE KiR) :
    SokE (bhE2EMirrorE σE kqE krE) (DrvS (u + 1)) := by walk_def bhE2EMirrorE

private theorem sokPre_checkProvCFuel {nFuel u : ℕ} {stE : Ex StT} {bndE : Ex bundleT}
    (hnFuel : nFuel ≤ b.q_total) (hst : SokE stE (StS u)) (hbnd : SokE bndE (WIO bundleT)) :
    SokC (checkProvCFuel Hk nFuel stE bndE) ((), ((), ())) := by walk_def checkProvCFuel

private theorem sokPre_partnerC {sE : Ex (e2eInitiatorEntryTy ℓ S)} {rE : Ex (e2eRespEntryTy ℓ S)}
    (hs : SokE sE (initEntryStepShp S ℓ nIO Pt)) (hr : SokE rE (respEntryStepShp S ℓ nIO Pt)) :
    SokC (partnerC Hk sE rE) () := by walk_def partnerC

private theorem sokPre_partnerRandKeyCFuel {nFuel L : ℕ}
    {respE : Ex (.list (e2eRespEntryTy ℓ S))} {sE : Ex (e2eInitiatorEntryTy ℓ S)}
    (hnFuel : nFuel ≤ b.q_total) (hresp : SokE respE (L, respEntryStepShp S ℓ nIO Pt))
    (hs : SokE sE (initEntryStepShp S ℓ nIO Pt)) :
    SokC (partnerRandKeyCFuel Hk nFuel respE sE) (show Shp (.opt (LT drKeyT)) from WT 0 B9 drKeyT) := by
  walk_def partnerRandKeyCFuel [sokPre_partnerC]

private theorem sokPre_checkSeenEFuel {nFuel u : ℕ}
    {usedE : Ex (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32)))))}
    {kE : Ex .nat} {pqIdE spkIdE : Ex PU32} {ekAE : Ex (PB 32)}
    (hnFuel : nFuel ≤ b.q_total) (hu : UBnd u)
    (hused : SokE usedE (WT (4 * u) B9 (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32)))))))
    (hk : SokE kE (2 ^ 32 : ℕ)) (hpq : SokE pqIdE (WTB nIO .pu32))
    (hspk : SokE spkIdE (WTB nIO .pu32)) (hek : SokE ekAE (WTB nIO (.pbytes 32))) :
    SokE (checkSeenEFuel (S := S) Hk nFuel usedE kE pqIdE spkIdE ekAE)
      ((), WT (4 * (u + 1)) B9 (.list (.prod .nat (.prod PU32 (.prod PU32 (PB 32)))))) := by
  walk_def checkSeenEFuel

private theorem sokPre_acceptKeysC {ikSkE spkSkE : Ex (PB 32)} {opkSkE : Ex (.opt (PB 32))}
    {pqSkE : Ex (PB 3168)} {tpE rpE : Ex .bool} {hdrE : Ex hdrT}
    (hik : SokE ikSkE (WTB B9 (.pbytes 32))) (hspk : SokE spkSkE (WTB B9 (.pbytes 32)))
    (hopk : SokE opkSkE (show Shp (.opt (LT (PB 32))) from WTB B9 (.pbytes 32)))
    (hpq : SokE pqSkE (WTB B9 (.pbytes 3168))) (htp : SokE tpE ()) (hrp : SokE rpE ())
    (hhdr : SokE hdrE (WIO hdrT)) :
    SokC (acceptKeysC Hk ikSkE spkSkE opkSkE pqSkE tpE rpE hdrE)
      (show Shp (.opt (LT drKeyT)) from W17 drKeyT) := by walk_def acceptKeysC

private theorem sokPre_recordRespCFuel {nFuel u : ℕ} {stE : Ex StT} {rE : Ex (e2eRespEntryTy ℓ S)}
    (hnFuel : nFuel ≤ b.q_total) (hu : UBnd u)
    (hst : SokE stE (stPreRespShp S ℓ nIO Pt u (u + 1))) (hr : SokE rE (respEntryStepShp S ℓ nIO Pt)) :
    SokC (recordRespCFuel Hk nFuel stE rE) (StS (u + 1)) := by walk_def recordRespCFuel [sokPre_partnerC]

private theorem sokPre_sidKeyE {bCap : ℕ} {sE : Ex cSidT} (hs : SokE sE (WT 0 bCap cSidT)) :
    SokE (sidKeyE Hk sE) (3, (2 ^ 32, (2 ^ 32, 2 ^ 32))) := by walk_def sidKeyE

private theorem sokPre_sidEqE {b₁ b₂ : ℕ} {aE bE : Ex cSidT}
    (ha : SokE aE (WT 0 b₁ cSidT)) (hb : SokE bE (WT 0 b₂ cSidT)) :
    SokE (sidEqE Hk aE bE) () := by walk_def sidEqE [sokPre_sidKeyE]

private theorem sokPre_isTestableEFuel {nFuel u bSid : ℕ} {stE : Ex StT} {sidE : Ex cSidT}
    (hnFuel : nFuel ≤ b.q_total) (hst : SokE stE (StS u)) (hsid : SokE sidE (WT 0 bSid cSidT)) :
    SokE (isTestableEFuel Hk nFuel stE sidE) () := by walk_def isTestableEFuel [sokPre_sidEqE]

private theorem sokPre_findHonestCFuel {nFuel L bPk : ℕ}
    {prinsE : Ex (.list (.prod .nat (e2ePrincipalEntryTy (ℓ := ℓ))))} {pkE : Ex (PB 32)}
    (hnFuel : nFuel ≤ b.q_total) (hbPk : bPk ≤ B9)
    (hprins : SokE prinsE (L, (2 ^ 32, prinEntryStepShp ℓ nIO Pt))) (hpk : SokE pkE (WTB bPk (.pbytes 32))) :
    SokC (findHonestCFuel (S := S) Hk nFuel prinsE pkE) (2 ^ 32, prinEntryStepShp ℓ nIO Pt) := by
  walk_def findHonestCFuel

private theorem sokPre_initPrin1KeyBFuel {nFuel u : ℕ} (st : Var Γ StT) {uE : Ex FId}
    (_hnFuel : nFuel ≤ b.q_total) (hu : UBnd u) (hst : ε.get (liftVar st) = StS u) (huE : SokE uE F32) :
    SokC (initPrin1KeyBFuel Hk nFuel st uE) (KiR, StS (u + 1)) := by walk_def initPrin1KeyBFuel

private theorem sokPre_corruptBFuel {nFuel u : ℕ} (st : Var Γ StT) {uE : Ex FId}
    (_hnFuel : nFuel ≤ b.q_total) (hst : ε.get (liftVar st) = StS u) (huE : SokE uE F32) :
    SokC (corruptBFuel Hk nFuel st uE) (KiR, StS (u + 1)) := by walk_def corruptBFuel

private theorem sokPre_genSpkBFuel {nFuel u : ℕ} (st : Var Γ StT) {uE : Ex FId} {jE : Ex FRv}
    (hnFuel : nFuel ≤ b.q_total) (hu : UBnd u) (hst : ε.get (liftVar st) = StS u)
    (huE : SokE uE F32) (hjE : SokE jE F32) :
    SokC (genSpkBFuel Hk nFuel st uE jE) (KiR, StS (u + 1)) := by walk_def genSpkBFuel

private theorem sokPre_genOpkBFuel {nFuel u : ℕ} (st : Var Γ StT) {uE : Ex FId} {jE : Ex FRv} {oE : Ex FOp}
    (_hnFuel : nFuel ≤ b.q_total) (hu : UBnd u) (hst : ε.get (liftVar st) = StS u)
    (huE : SokE uE F32) (hjE : SokE jE F32) (hoE : SokE oE F32) :
    SokC (genOpkBFuel Hk nFuel st uE jE oE) (KiR, StS (u + 1)) := by walk_def genOpkBFuel

private theorem sokPre_initiateCFuel {nFuel u : ℕ} (st : Var Γ StT)
    {sidE : Ex cSidT} {uE : Ex FId} {bndE : Ex bundleT}
    (hnFuel : nFuel ≤ b.q_total) (hu : UBnd u) (hst : ε.get (liftVar st) = StS u)
    (hsid : SokE sidE (W17 cSidT)) (huE : SokE uE F32) (hbnd : SokE bndE (WIO bundleT)) :
    SokC (initiateCFuel Hk nFuel st sidE uE bndE) (KiR, StS (u + 1)) := by
  walk_def initiateCFuel [sokPre_sidEqE, sokPre_findHonestCFuel, sokPre_checkProvCFuel,
    sokPre_partnerRandKeyCFuel]

private theorem sokPre_acceptOpkBFuel {nFuel u : ℕ} (st : Var Γ StT)
    {kE : Ex FId} {jE : Ex FRv} {oE : Ex FOp} {hdrE : Ex hdrT}
    (hnFuel : nFuel ≤ b.q_total) (hu : UBnd u) (hst : ε.get (liftVar st) = StS u)
    (hkE : SokE kE F32) (hjE : SokE jE F32) (hoE : SokE oE F32) (hhdr : SokE hdrE (WIO hdrT)) :
    SokC (acceptOpkBFuel Hk nFuel st kE jE oE hdrE) (KiR, StS (u + 1)) := by
  walk_def acceptOpkBFuel [sokPre_findHonestCFuel, sokPre_checkSeenEFuel, sokPre_acceptKeysC,
    sokPre_recordRespCFuel]

private theorem sokPre_acceptNoOpkBFuel {nFuel u : ℕ} (st : Var Γ StT)
    {kE : Ex FId} {jE : Ex FRv} {lE : Ex FNo} {hdrE : Ex hdrT}
    (hnFuel : nFuel ≤ b.q_total) (hu : UBnd u) (hst : ε.get (liftVar st) = StS u)
    (hkE : SokE kE F32) (hjE : SokE jE F32) (hlE : SokE lE F32) (hhdr : SokE hdrE (WIO hdrT)) :
    SokC (acceptNoOpkBFuel Hk nFuel st kE jE lE hdrE) (KiR, StS (u + 1)) := by
  walk_def acceptNoOpkBFuel [sokPre_findHonestCFuel, sokPre_checkSeenEFuel, sokPre_acceptKeysC,
    sokPre_recordRespCFuel]

private theorem sokPre_testBFuel {nFuel u uOut bSid : ℕ} (st : Var Γ StT) {sidE : Ex cSidT}
    (hnFuel : nFuel ≤ b.q_total) (huOut : u ≤ uOut) (hst : ε.get (liftVar st) = StS u)
    (hsid : SokE sidE (WT 0 bSid cSidT)) :
    SokC (testBFuel Hk nFuel st sidE) (KiR, StS uOut) := by
  walk_def testBFuel [sokPre_isTestableEFuel, sokPre_sidEqE]

private theorem sokPre_ro1KeyRealB {u : ℕ} (st : Var Γ StT) {secE : Ex (PB 192)}
    (hst : ε.get (liftVar st) = StS u) (hsec : SokE secE (WTB nIO (.pbytes 192))) :
    SokC (ro1KeyRealB Hk st secE) (KiR, StS (u + 1)) := by walk_def ro1KeyRealB

private theorem sokPre_revealBFuel {nFuel u bSid : ℕ} (st : Var Γ StT) {sidE : Ex cSidT}
    (hnFuel : nFuel ≤ b.q_total) (hst : ε.get (liftVar st) = StS u) (hsid : SokE sidE (WT 0 bSid cSidT)) :
    SokC (revealBFuel Hk nFuel st sidE) (KiR, StS (u + 1)) := by walk_def revealBFuel [sokPre_sidEqE]

private theorem sokPre_registerB {u : ℕ} (st : Var Γ StT) {skE : Ex (PB 32)} (hu : UBnd u)
    (hst : ε.get (liftVar st) = StS u) (hsk : SokE skE (WTB nIO (.pbytes 32))) :
    SokC (registerB Hk st skE) (KiR, StS (u + 1)) := by walk_def registerB

private theorem sokPre_revealSpkBFuel {nFuel u uOut : ℕ} (st : Var Γ StT) {uE : Ex FId} {jE : Ex FRv}
    (hnFuel : nFuel ≤ b.q_total) (huOut : u ≤ uOut) (hst : ε.get (liftVar st) = StS u)
    (huE : SokE uE F32) (hjE : SokE jE F32) :
    SokC (revealSpkBFuel Hk nFuel st uE jE) (KiR, StS uOut) := by walk_def revealSpkBFuel

private theorem sokPre_pqxdh1KeyRealStepClampedC {nAdv u : ℕ} {stE : Ex StT} {qE : Ex cKiQT}
    (hnAdv : nAdv ≤ b.q_total) (hu : UBnd u) (hst : SokE stE (StS u)) (hq : SokE qE (WIO cKiQT)) :
    SokC (pqxdh1KeyRealStepClampedC (Pt := Pt) ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        cIface nAdv stE qE) (KiR, StS (u + 1)) := by
  walk_def pqxdh1KeyRealStepClampedC [sokPre_initPrin1KeyBFuel, sokPre_corruptBFuel,
    sokPre_genSpkBFuel, sokPre_genOpkBFuel, sokPre_initiateCFuel, sokPre_acceptOpkBFuel,
    sokPre_acceptNoOpkBFuel, sokPre_testBFuel, sokPre_ro1KeyRealB, sokPre_revealBFuel,
    sokPre_registerB, sokPre_revealSpkBFuel]

private theorem sokPre_pqxdhTestStepC {nFuel u : ℕ} {stE : Ex StT} {sidE : Ex cSidT}
    (hnFuel : nFuel ≤ b.q_total) (hst : SokE stE (StS u)) (hsid : SokE sidE (W17 cSidT)) :
    SokC (pqxdhTestStepC (Pt := Pt) ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        cIface nFuel stE sidE) (KiR, StS u) := by walk_def pqxdhTestStepC [sokPre_testBFuel]

private theorem sokPre_pqxdhRevealSpkStepC {nFuel u : ℕ} {stE : Ex StT} {uE : Ex FId} {jE : Ex FRv}
    (hnFuel : nFuel ≤ b.q_total) (hst : SokE stE (StS u)) (huE : SokE uE F32) (hjE : SokE jE F32) :
    SokC (pqxdhRevealSpkStepC (Pt := Pt) ℓ S MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
        cIface nFuel stE uE jE) (KiR, StS u) := by walk_def pqxdhRevealSpkStepC [sokPre_revealSpkBFuel]

private theorem sokPre_prepStartSpkE {qSt nPrins nBundles nOpks nSends u : ℕ}
    {σE : Ex DrvT} {sidE : Ex cSidT}
    (hqSt : qSt ≤ qStart) (hnP : nPrins ≤ b.q_total) (hnB : nBundles ≤ b.q_total)
    (hnO : nOpks ≤ b.q_total) (hnS : nSends ≤ b.q_total)
    (hσ : SokE σE (DrvS u)) (hsid : SokE sidE (W17 cSidT)) :
    SokE (prepStartSpkE qSt nPrins nBundles nOpks nSends σE sidE)
      (show Shp (.opt (LT (.prod FId FRv))) from (F32, F32)) := by
  walk_def prepStartSpkE [sokPre_sidEqE]

private theorem sokPre_guardFindBundleE_aux {nBundles u : ℕ}
    {bundlesE : Ex (.list (e2eMirrorBundleEntryTy S))} {bndE : Ex bundleT} {hdrE : Ex hdrT}
    (hnB : nBundles ≤ b.q_total) (hb : SokE bundlesE (WT (2 * u) (2 ^ 17) (.list (e2eMirrorBundleEntryTy S))))
    (hbnd : SokE bndE (WT 0 B9 bundleT)) (hhdr : SokE hdrE (W17 hdrT)) :
    SokE (guardFindBundleE nBundles bundlesE bndE hdrE)
      (show Shp (.opt (LT (.prod FId FRv))) from (F32, F32)) := by walk_def guardFindBundleE

private theorem sokPre_guardCheckPrinOpkE_aux {nPrins nOpks u : ℕ}
    {baseE : Ex (e2eMirrorBaseTy S ℓ)} {ujE : Ex (.prod FId FRv)} {bndE : Ex bundleT}
    (hnP : nPrins ≤ b.q_total) (hnO : nOpks ≤ b.q_total)
    (hbase : SokE baseE (mirStepShp S ℓ nIO u Pt)) (huj : SokE ujE (F32, F32))
    (hbnd : SokE bndE (WT 0 B9 bundleT)) :
    SokE (guardCheckPrinOpkE nPrins nOpks baseE ujE bndE) () := by walk_def guardCheckPrinOpkE

private theorem sokPre_guardOpkAvailableE_aux {qSt nCons u : ℕ}
    {metaE : Ex (.list (e2eInstMetaTy S ℓ))} {consE : Ex (.list (.prod FId (.prod FRv FOp)))}
    {ujE : Ex (.prod FId FRv)} {bndE : Ex bundleT}
    (hqSt : qSt ≤ qStart) (hnC : nCons ≤ b.q_total)
    (hm : SokE metaE (min (qStart + 1) u, W17 (e2eInstMetaTy S ℓ)))
    (hco : SokE consE (WT (2 * u) (2 ^ 17) (.list (.prod FId (.prod FRv FOp)))))
    (huj : SokE ujE (F32, F32)) (hbnd : SokE bndE (WT 0 B9 bundleT)) :
    SokE (guardOpkAvailableE qSt nCons metaE consE ujE bndE) () := by walk_def guardOpkAvailableE

private theorem sokPre_bhE2EGuardE_aux {qSt nPrins nBundles nOpks nSends u : ℕ}
    {σE : Ex DrvT} {sidE : Ex cSidT}
    (hqSt : qSt ≤ qStart) (hnP : nPrins ≤ b.q_total) (hnB : nBundles ≤ b.q_total)
    (hnO : nOpks ≤ b.q_total) (hnS : nSends ≤ b.q_total)
    (hσ : SokE σE (DrvS u)) (hsid : SokE sidE (W17 cSidT)) :
    SokE (bhE2EGuardE qSt nPrins nBundles nOpks nSends σE sidE)
      (show Shp (.opt (LT (.prod hdrT (.prod bundleT (.prod FId FRv))))) from
        (W17 hdrT, (WT 0 B9 bundleT, (F32, F32)))) := by
  walk_def bhE2EGuardE [sokPre_sidEqE, sokPre_guardFindBundleE_aux,
    sokPre_guardCheckPrinOpkE_aux, sokPre_guardOpkAvailableE_aux]

local macro "e2eA" : term => do
  let mp := Lean.mkIdent `MP; let h := Lean.mkIdent `H
  let h8 := Lean.mkIdent `hcap8ℓ; let hf := Lean.mkIdent `hcapFit
  `(($h).sokPre_e2e $mp $h8 $hf (by e2e_lin_tac) (by e2e_shp_tac))

local macro "e2eR" : term => do
  let mp := Lean.mkIdent `MP; let h := Lean.mkIdent `H
  let h8 := Lean.mkIdent `hcap8ℓ; let hf := Lean.mkIdent `hcapFit
  `(($h).sokPre_e2e $mp $h8 $hf (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))

section
attribute [local semireducible] SOKPre

private theorem sokPre_initFixedSpkBobE {u : ℕ}
    {idsE : Ex (.prod IdKey IdKey)} {keysE : Ex (.prod BV256 (.prod (.prod BV256 BV256) BV256))}
    (hids : SokE idsE Id256) (hkeys : SokE keysE (B256, ((B256, B256), B256))) :
    SokE (initFixedSpkBobE idsE keysE) (2 ^ 20 + (4 * u + 4), 2 ^ 25) := by
  have hnIO18 := H.hnIO_18; unfold initFixedSpkBobE; dsimp only [eLet, v, Ext.wk]
  exact sokPre_e2e_letE (sokPre_e2e_pair hids hkeys)
    (sokPre_e2e_letE (Sa := ((2, 256), B256)) e2eA
      (sokPre_e2e_letE (Sa := WTB (2 ^ 17) (.bytes 32)) e2eA e2eA))

private theorem sokPre_initFixedSpkAliceE {u : ℕ}
    {idsE : Ex (.prod IdKey IdKey)}
    {keysE : Ex (.prod BV256 (.prod (.prod BV256 BV256) (.prod BV256 BV256)))}
    (hids : SokE idsE Id256) (hkeys : SokE keysE (B256, ((B256, B256), (B256, B256)))) :
    SokE (initFixedSpkAliceE idsE keysE) (2 ^ 20 + (4 * u + 4), 2 ^ 25) := by
  have hnIO18 := H.hnIO_18; unfold initFixedSpkAliceE; dsimp only [eLet, eCaseOpt, v, Ext.wk]
  exact sokPre_e2e_letE (sokPre_e2e_pair hids hkeys)
    (sokPre_e2e_letE (Sa := ((2, 256), (((2, 256), B256), WTB (2 ^ 17) (.bytes 32)))) e2eA
      (sokPre_e2e_caseOpt (Sa := (B256, B256)) e2eA e2eA e2eA))

end

private theorem sokPre_initFixedSpkGsE {u : ℕ}
    {idsE : Ex (.prod IdKey IdKey)}
    {argE : Ex (.prod BV256 (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))}
    (hids : SokE idsE Id256) (harg : SokE argE (B256, (((B256, B256), (B256, B256)), ()))) :
    SokE (initFixedSpkGsE idsE argE) (gsStepShp ℓ u Pt) := by
  unfold initFixedSpkGsE; dsimp only [eLet, v, Ext.wk]
  let t0 : Ty (e2eSig ℓ) := .prod (.prod IdKey IdKey)
    (.prod BV256 (.prod (.prod (.prod BV256 BV256) (.prod BV256 BV256)) .bool))
  exact sokPre_e2e_letE (Γ := Γ) (sokPre_e2e_pair (Γ := Γ) hids harg)
    (sokPre_e2e_pair (Γ := t0 :: Γ)
      (sokPre_e2e_pair (Γ := t0 :: Γ)
        (sokPre_initFixedSpkAliceE (Γ := t0 :: Γ) MP H hcap8ℓ hcapFit
          (H.sokPre_e2e (Γ := t0 :: Γ) MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))
          (H.sokPre_e2e (Γ := t0 :: Γ) MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _)))
        (sokPre_initFixedSpkBobE (Γ := t0 :: Γ) MP H hcap8ℓ hcapFit
          (H.sokPre_e2e (Γ := t0 :: Γ) MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))
          (H.sokPre_e2e (Γ := t0 :: Γ) MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_dsimp_walk; exact le_refl _ _))))
      (H.sokPre_e2e (Γ := t0 :: Γ) MP hcap8ℓ hcapFit (by e2e_lin_tac) (by e2e_shp_tac)))

private theorem sokPre_finishStartSlotE {u : ℕ}
    {gHitE : Ex (.prod cSidT (.prod hdrT (.prod bundleT (.prod FId FRv))))}
    {argsE : Ex (.prod keyIndRT (.prod keyIndRT (.prod BV256 (.opt .bool))))}
    (hgh : SokE gHitE (W17 cSidT, (W17 hdrT, (WT 0 B9 bundleT, (F32, F32)))))
    (hargs : SokE argsE (KiR, (KiR, (B256, ())))) :
    SokE (finishStartSlotE gHitE argsE)
      (show Shp (.opt (LT (.prod (e2eModelInstTy S ℓ) (e2eInstMetaTy S ℓ)))) from
        (instElStepShp S ℓ u Pt, W17 (e2eInstMetaTy S ℓ))) := by
  walk_def finishStartSlotE [sokPre_initFixedSpkGsE]

private theorem sokPre_finishStartSpkC {qSt nPrins nBundles nOpks nSends u : ℕ}
    {bModeE : Ex (.opt .bool)} {σE : Ex DrvT} {sidE : Ex cSidT} {kr1E kr2E : Ex keyIndRT} {acE : Ex BV256}
    (hqSt : qSt ≤ qStart) (hnP : nPrins ≤ b.q_total) (hnB : nBundles ≤ b.q_total)
    (hnO : nOpks ≤ b.q_total) (hnS : nSends ≤ b.q_total)
    (hbm : SokE bModeE ()) (hσ : SokE σE (DrvS u)) (hsid : SokE sidE (W17 cSidT))
    (hkr1 : SokE kr1E KiR) (hkr2 : SokE kr2E KiR) (hac : SokE acE B256) :
    SokC (finishStartSpkC cIface qSt nPrins nBundles nOpks nSends bModeE σE sidE kr1E kr2E acE)
      (prefixPauseShp qStart, DrvS (u + 1)) := by
  walk_def finishStartSpkC [sokPre_bhE2EGuardE_aux, sokPre_finishStartSlotE]

end E2EHelpers

local notation "AO" => atomicE2EOps ℓ MP.P MP.sp.C MP.sp.K MP.sp.decT MP.sp.encT
local notation "SokA" ε:arg e:arg U:arg => SOKPre w ℓ capS MP H.hw0 ε (Comp.ret e) U
local notation "SokP" ε:arg c:arg U:arg => SOKPre w ℓ capS MP H.hw0 ε c U
local notation "rPair" => sokPre_ret_pair
local notation "rFst" => sokPre_ret_fst
local notation "rSnd" => sokPre_ret_snd
local notation "rInl" => sokPre_ret_inl
local notation "sokP" f:arg => f MP H hcap8ℓ hcapFit

theorem sokPre_promoteSlotKHaltedC
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {qSt u Sk : ℕ}
    {kE : Expr AO Γ .nat} {idxOptE : Expr AO Γ (.opt .nat)} {σE : Expr AO Γ (drvTy S ℓ Pt)}
    (hqSt : qSt ≤ qStart) (hSk : Sk ≤ qStart)
    (hk : SokA ε kE Sk) (hidx : SokA ε idxOptE (prefixPauseShp qStart)) (hσ : SokA ε σE (DrvS u)) :
    SokP ε (promoteSlotKHaltedC qSt kE idxOptE σE)
      ((prefixPauseShp qStart, DrvS u),
        ((((2, 256), ((2, 256), (1, 256))) : Shp (prefixCtxT (ℓ := ℓ) (Pt := Pt))),
          (prefixPauseShp qStart, DrvS u))) := by
  have hnIO18 := H.hnIO_18; unfold promoteSlotKHaltedC promoteSlotKC
  refine sokPre_lift1Comp (rPair hk (rPair hidx hσ)) ?_; sok_walk

theorem sokPre_finishPrefixHaltedClampedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σE : Expr AO Γ (drvTy S ℓ Pt)} {bOutE flipE : Expr AO Γ .bool}
    (hb' : b'.q_total ≤ b.q_total) (_hu : UBnd u)
    (hσ : SokA ε σE (DrvS u)) (hbOut : SokA ε bOutE ()) (hflip : SokA ε flipE ()) :
    SokP ε (finishPrefixHaltedClampedC b' qStart σE bOutE flipE) () := by
  have hnIO18 := H.hnIO_18; unfold finishPrefixHaltedClampedC finishPrefixClampedC
  refine sokPre_lift1Comp (rPair hσ (rPair hbOut hflip)) ?_; sok_walk

theorem sokPre_extSmStepHaltedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {qSt u Sk : ℕ}
    {kE : Expr AO Γ .nat} {σE : Expr AO Γ (drvTy S ℓ Pt)} {sqE : Expr AO Γ (smQT (ℓ := ℓ) (Pt := Pt))}
    (hb' : b'.q_total ≤ b.q_total) (hqSt : qSt ≤ qStart) (hSk : Sk ≤ qStart)
    (hk : SokA ε kE Sk) (hσ : SokA ε σE (DrvS u))
    (hsq : SokA ε sqE (wireTightShp ℓ (2 ^ 32) 0 nIO (smQT (ℓ := ℓ) (Pt := Pt)))) :
    SokP ε (extSmStepHaltedC b' qSt kE σE sqE) (extSmRShp w ℓ capS Pt, DrvS u) := by
  have hnIO18 := H.hnIO_18
  have hsq' : SokA ε sqE (wireTightShp ℓ (2 ^ 32) 0 nIO (liftTy (Pt := Pt) CryptoVerification.E2E.Costed.smQT)) := hsq
  unfold extSmStepHaltedC extSmStepC
  refine sokPre_lift1Comp (rPair hk (rPair hσ hsq')) ?_
  sok_walk [sokP sokPre_bhE2EDrvInstCleanE, sokP sokPre_filterSmQueryE]

theorem sokPre_kiStepHaltedClampedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ}
    {σE : Expr AO Γ (drvTy S ℓ Pt)} {kqE : Expr AO Γ (keyIndQT (ℓ := ℓ) (Pt := Pt) S)}
    (hb' : b'.q_total ≤ b.q_total) (hu : UBnd u) (hσ : SokA ε σE (DrvS u))
    (hkq : SokA ε kqE (wireTightShp ℓ (2 ^ 32) 0 nIO (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.keyIndQT S)))) :
    SokP ε (kiStepHaltedClampedC qStart b' σE kqE) (prefixRespShp w ℓ qStart nIO capS S Pt, DrvS (u + 1)) := by
  have hnIO18 := H.hnIO_18; unfold kiStepHaltedClampedC kiStepBodyClampedC
  refine sokPre_bind (U₁ := (kiRespShp ℓ nIO Pt, DrvS (u + 1))) ?_ ?_
  · refine sokPre_lift1Comp (rPair hσ hkq) ?_
    sok_walk [sokP sokPre_kiQueryOkE, sokP sokPre_pqxdh1KeyRealStepClampedC, sokPre_bhE2EMirrorE MP H]
  · dsimp only [Expr.v0, prefixRespShp]
    exact rPair (rInl (rInl (rFst (sokPre_var MP H.hw0 _ .zero)))) (rSnd (sokPre_var MP H.hw0 _ .zero))

theorem sokPre_localStartHaltedClampedC {b' : QueryBudget}
    {Γ : List (Ty (atomicSig ℓ Pt))} {ε : AEnv Γ} {u : ℕ} (bm : Bool)
    {σHE : Expr AO Γ (.prod (drvTy S ℓ Pt) (.list (sessHTy ℓ Pt)))}
    {sidE : Expr AO Γ (sidT (ℓ := ℓ) (Pt := Pt) S)}
    (hb' : b'.q_total ≤ b.q_total) (hσH : SokA ε σHE (PreS u))
    (hsid : SokA ε sidE (wireTightShp ℓ (2 ^ 32) 0 (2 ^ 17)
      (liftTy (Pt := Pt) (CryptoVerification.E2E.Costed.sidT S)))) :
    SokP ε (localStartHaltedClampedC b' qStart bm σHE sidE) (prefixPauseShp qStart, PreS (u + 1)) := by
  have hnInst1 : Fits w (min qStart (min b'.q_total S.N_send_tot) + 1) := H.fits_linear (by omega)
  have hKL : min (min qStart (min b'.q_total S.N_send_tot) + 1) (min (qStart + 1) u + 1) ≤
      min (qStart + 1) (u + 1) := by omega
  have hSessLMono : Shp.Le (.list (sessHTy ℓ Pt))
      (min (qStart + 1) u, sessHStepShp ℓ u Pt) (min (qStart + 1) (u + 1), sessHStepShp ℓ (u + 1) Pt) :=
    ⟨min_le_min_left _ (Nat.le_succ u), sessHStepShp_mono (Nat.le_succ u)⟩
  have hnIO18 := H.hnIO_18; unfold localStartHaltedClampedC localStartBodyClampedC
  let sv := fun {Δ} {τ} (ε' : AEnv Δ) (v : Var Δ τ) => sokPre_var (capS := capS) MP H.hw0 ε' v
  refine sokPre_bind (rPair hσH hsid) (sokPre_bind
    (U₁ := ((prefixPauseShp qStart, DrvS (u + 1)), (1, 256))) ?_ ?_)
  · refine sokPre_lift1Comp (rPair (rFst (rFst (sv _ .zero))) (rSnd (sv _ .zero))) ?_
    sok_walk [sokP sokPre_prepStartSpkE, sokP sokPre_pqxdhTestStepC,
      sokP sokPre_pqxdhRevealSpkStepC, sokP sokPre_finishStartSpkC]
  · exact rPair (rFst (rFst (sv _ .zero))) (rPair (rSnd (rFst (sv _ .zero)))
      (sokPre_ret_caseOpt (rFst (rFst (sv _ .zero)))
        (sokPre_mono hSessLMono (rSnd (rFst (sv _ (.succ .zero)))))
        (sokPre_ret_caseOpt (rSnd (sv _ (.succ .zero)))
          (sokPre_mono hSessLMono (rSnd (rFst (sv _ (.succ (.succ .zero))))))
          (sokPre_snocAtomicE MP H hnInst1 hKL
            (sokPre_mono (U₁ := (min (qStart + 1) u, sessHStepShp ℓ u Pt))
              ⟨le_rfl, sessHStepShp_mono (Nat.le_succ u)⟩
              (rSnd (rFst (sv _ (.succ (.succ (.succ .zero)))))))
            ((sokP sokPre_initKemFailSessionTrackE2EE) (sv _ .zero))))))

end Subprogs

end Computational.Proofs.WordRAM.Form1.Composition.CompRegimeSOK
