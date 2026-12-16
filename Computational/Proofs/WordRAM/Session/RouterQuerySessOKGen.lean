/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SlotOtccaSessOK  -- proof-setup: allow-public-import BaseSampBounds, SessOK.liftPureOp, and RouterMacroCerts types appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSubstExt  -- proof-setup: allow-public-import SubstOK, SubstSrcOK, and fsMultiSampMacro_subst_sessOK appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import kitSessTriple_substQueryRed and kitSessTriple_compileFsMultiAtomic appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RedFSAuthPkg  -- proof-setup: allow-public-import RouterQueryCert appears in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Session.Fig8ProtoLen

public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates
public import Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst  -- proof-setup: allow-public-import shared SR-10 router definitions and certificates

/-!
# SR-10 Router Query Certificates — `RouterQuerySessOKGen`

**Not trusted.** Monadic `HybridCosted` subroutine certificates: `liftCallC_real`,
`liftCallC_slot`, `prependNewSkippedBody`, `prgGenOp`, `genStepKcBody`, `genUpToBody`,
`revealBody`, `chainFromBody`, `senderKeyBody`, and `corruptSenderBody`.
-/

public section

set_option autoImplicit false
set_option linter.unusedSimpArgs false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Costed (bt fsSig rssTy)
open CryptoGames.FSAEAD.Thm5.Costed (appendKcE callC chainFromBody chainFromC corruptSenderBody
  genStepKcBody genUpToBody hsB hsChalls hsCorrAt hsCorrKey hsEnded hsInTransit hsKeysT hsLastSent
  hsLf hsNKeys hsRecvIdx hsSkipped hsWin kcTy mkHS prependNewSkippedBody prgGenE revealBody
  senderKeyBody slotTy stTy withKcE)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalCiphertextWithSalt32 LibsignalMsgPublicPart
  lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSession (LCt)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV256 Comp Env Expr Iface Ops OTCCATag Sig Ty UniformSamplerTag Var
  atomicFig8Ops atomicFsOps atomicSessionOps atomicSig coinOnlyBaseIface fsSendStT
  fsaeadHeaderIface slotOtccaTargetIface)

namespace Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen

open Computational.Proofs.ReductionDsl.FsAtomicBundles (hybBaseTy hybOpMacro multiMacroBundle
  prgZeroMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compilePureComp
  compilePureExpr mapPureCtx)
open Computational.Proofs.ReductionDsl.FsAtomicOps (chainGenExpr clampedProtoSignalCodec)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (hybSessStTy liftBaseSamp
  liftEnvFst liftFsCoinComp liftFsExpr liftFsSlotComp renId1 substExpr substQueryComp)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX
  SessOK.liftRe_bind SessOK.liftRe_ret)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReExprSOK (aExprL aWorkL liftReE_sound)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_caseOpt_any
  SessOK.liftRe_caseSum_any SessOK.liftRe_ite_any SessOK.liftRe_iter_any
  SessOK.liftRe_sample_bv256 SessOK.ret_dest)
open Computational.Proofs.WordRAM.Session.RouterMacroCerts (FsMultiRouterBudget HybSessInv
  RouterHooks fit_bytesLit le_maxWNat_of_fits maxWNat sat_bv256 SessOK.liftReE_letE
  SessOK.liftRe_renId1)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK)
open Computational.Proofs.WordRAM.Session.RouterSubstExt (SessOK.liftReE_pair dropReSamp_eq)
open Computational.Proofs.WordRAM.Session.SlotOtccaSessOK (BaseSampBounds SessOK.liftPureOp)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKAsym (HybHsAtomTy
  SessOK.liftRe_ret_pure SessOK.opaqueB_le ShieldLe exprWork_zero_of_noOpsB liftQFree_of_noOpsB
  noOpsB pureBoundE)
open Computational.Proofs.WordRAM.Session.RouterQuerySessOKSubst (compilePureComp_renameM_eq
  envTopFst liftFsCoinComp_renameM_eq liftFsSlotComp_renameM_eq noMLoopsB
  noMLoopsB_compilePureComp noMLoopsB_liftFsSlotComp noOpsB_compilePureExpr noOpsB_liftFsExpr
  pureBoundE_compilePureExpr pureBoundE_liftFsExpr substQueryComp_renameM_eq)

section HybMonadicSubroutines

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey} {hw0 : 0 < w}
  {Af : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
        (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}
  {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
      (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "I0" => fsaeadHeaderIface ℓ Pt
local notation "SOF" => SessOK w (aEnc ℓ Pt) Af Wdf
local notation "LRc" c:max => liftReC C K Dh encPt encT decT lam I0 hw0 c
local notation "LRe" e:max => liftReE C K Dh encPt encT decT lam I0 hw0 e
local notation "M0" => prgZeroMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "Ae" => lAeadR C clampedProtoSignalCodec ℓ encT idOf
local notation "ChG" => lChainPRG C.F
local notation "RH(" capK ", " opW ")" =>
  RouterHooks (ℓ := ℓ) (Pt := Pt) (C := C) (Dh := Dh) (encPt := encPt) (encT := encT)
    (lam := lam) capK (maxWNat w) opW
local notation "SatBV(" capK ")" => Sat (aEnc ℓ Pt) BV256 (capK + 2, capK)
local notation "HInv(" capK ", " u ")" => HybSessInv capK u (maxWNat w)

/-- Compositional `real`-branch `SessOK` rule for `callC arg body`. -/
theorem SessOK.liftCallC_real {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ unifSpec}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ (coinOnlyBaseIface ℓ Pt))
    {Γ : List (Ty S₁)} {dom cod : Ty S₁}
    (arg : Expr O₁ Γ dom) (body : Comp O₁ I₁ (dom :: Γ) cod) (body0 : Comp O₁ I₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    {P : Env (mapPureCtx M.baseTy Γ) → Prop}
    {Qa : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy dom).denote → Prop}
    {Pm : (mapTy M.baseTy dom).denote → Prop}
    {Qm : (mapTy M.baseTy dom).denote → (mapTy M.baseTy cod).denote → Prop}
    {Q : Env (mapPureCtx M.baseTy Γ) → (mapTy M.baseTy cod).denote → Prop} {Ba Bm B : ℕ}
    (hm : SOF (fun ρ => Pm (envHd ρ)) (LRc (liftFsCoinComp (compilePureComp M body0)))
      (fun ρ y => Qm (envHd ρ) y) Bm)
    (ha : SOF P (LRe (liftFsExpr (compilePureExpr M arg))) Qa Ba)
    (hPm : ∀ ρ x, P ρ → Qa ρ x → Pm x)
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → Qm x y → Q ρ y) (hB : Ba + Bm ≤ B) :
    SOF P (LRc (liftFsCoinComp (compilePureComp M (.bind (.ret arg) body)))) Q B := by
  have heq : liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp M (.bind (.ret arg) body)) =
      .bind (.ret (liftFsExpr (compilePureExpr M arg)))
        ((liftFsCoinComp (compilePureComp M body0)).renameM renId1) := by
    subst hbody
    change Comp.bind (Comp.ret _) (liftFsCoinComp (compilePureComp M (body0.renameM renId1))) = _
    rw [compilePureComp_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0, liftFsCoinComp_renameM_eq]
  rw [heq]
  exact (SessOK.liftRe_bind ha ((SessOK.liftRe_renId1 hm).conseq
    (fun ρ' h => hPm (envTl ρ') (envHd ρ') h.1 h.2)
    (fun ρ' y h hy => hpost (envTl ρ') (envHd ρ') y h.1 h.2 hy) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

/-- Compositional `slot`-branch `SubstOK` rule for `callC arg body`. -/
theorem SubstOK.liftCallC_slot {S₁ : Sig} {O₁ : Ops S₁}
    {I₁ : Iface S₁ (CryptoGames.FSAEAD.Thm5.IndexedOtccaSpec
      (Header Pt × LibsignalMsgPublicPart) (Plain ℓ) LibsignalCiphertextWithSalt32)}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ (slotOtccaTargetIface ℓ Pt))
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {dom cod : Ty S₁} {rStTy : Ty (atomicSig ℓ Pt)}
    {qImpl : (g : OTCCATag) → Comp FOps (withAtomicSmp I0)
      [(slotOtccaTargetIface ℓ Pt).dom g, rStTy] (.prod ((slotOtccaTargetIface ℓ Pt).cod g) rStTy)}
    (envMap : ∀ ⦃u⦄, Var (mapPureCtx M.baseTy Γ) u → Expr FOps Δ u) (rExpr : Expr FOps Δ rStTy)
    (arg : Expr O₁ Γ dom) (body : Comp O₁ I₁ (dom :: Γ) cod) (body0 : Comp O₁ I₁ [dom] cod)
    (hbody : body = body0.renameM renId1)
    (hml : noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureComp M body0)) = true)
    {P : Env Δ → Prop} {Qa : Env Δ → ((mapTy M.baseTy dom).prod rStTy).denote → Prop}
    {Pm : ((mapTy M.baseTy dom).prod rStTy).denote → Prop}
    {Qm : ((mapTy M.baseTy dom).prod rStTy).denote → ((mapTy M.baseTy cod).prod rStTy).denote → Prop}
    {Q : Env Δ → ((mapTy M.baseTy cod).prod rStTy).denote → Prop} {Ba Bm B : ℕ}
    (hm : SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl (envTopFst (Δ := Δ)) (.snd (.var .zero))
      (fun ρ' => Pm (envHd ρ')) (liftFsSlotComp (compilePureComp M body0))
      (fun ρ' y => Qm (envHd ρ') y) Bm)
    (ha : SOF P (LRe (.pair (substExpr envMap (liftFsExpr (compilePureExpr M arg))) rExpr)) Qa Ba)
    (hPm : ∀ ρ xr, P ρ → Qa ρ xr → Pm xr) (hpost : ∀ ρ xr yr, P ρ → Qa ρ xr → Qm xr yr → Q ρ yr)
    (hB : Ba + Bm ≤ B) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Af Wdf (I₁ := slotOtccaTargetIface ℓ Pt)
      (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr P
      (liftFsSlotComp (compilePureComp M (.bind (.ret arg) body))) Q B := by
  refine .direct ?_
  have hSubEq : substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl envMap rExpr
        (liftFsSlotComp (compilePureComp M (.bind (.ret arg) body))) =
      .bind (.ret (.pair (substExpr envMap (liftFsExpr (compilePureExpr M arg))) rExpr))
        (substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl
          (envTopFst (Δ := Δ)) (.snd (.var .zero)) (liftFsSlotComp (compilePureComp M body0))) := by
    subst hbody
    change Comp.bind _ (substQueryComp (fun s {_} e => liftBaseSamp s e) qImpl
      (liftEnvFst envMap) (.snd (.var .zero)) (liftFsSlotComp (compilePureComp M (body0.renameM renId1)))) = _
    rw [compilePureComp_renameM_eq M renId1 renId1
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) body0, liftFsSlotComp_renameM_eq]
    exact congrArg (Comp.bind _) (substQueryComp_renameM_eq (fun s {_} e => liftBaseSamp s e) qImpl
      renId1 (liftEnvFst envMap) (envTopFst (Δ := Δ)) (.snd (.var .zero))
      (fun _ v => by cases v with | zero => rfl | succ w => cases w) _ hml)
  rw [hSubEq]
  exact (SessOK.liftRe_bind ha (hm.sessOK.conseq
    (fun ρ' h => hPm (envTl ρ') (envHd ρ') h.1 h.2)
    (fun ρ' yr h hy => hpost (envTl ρ') (envHd ρ') yr h.1 h.2 hy) le_rfl)).conseq
    (fun _ h => h) (fun _ _ _ h => h) hB

/-! #### 1. `prependNewSkippedBody` (`real`, `0` work, `0` queries) -/

theorem prependNewSkippedBody_real_sessOK {capK u uMax qR j : ℕ} (hu : u ≤ uMax)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) :
    SOF (fun ρ : Env (S := atomicSig ℓ Pt) [.prod .nat (.prod .nat (.tbl .bool))] =>
        (envHd ρ).1 ≤ u * (maxForwardJumps + 1) ∧
        (envHd ρ).2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
        (∀ idx, (envHd ρ).2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)))
      (LRc (liftFsCoinComp (compilePureComp M0 (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps))))
      (fun _ out => ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have hLimFit : (u + 1) * (maxForwardJumps + 1) < 2 ^ w := by
    have := Nat.mul_le_mul_right (maxForwardJumps + 1) (Nat.add_le_add_right hu 1); omega
  have hSkipFit : Fits w maxForwardJumps := by
    have := Nat.le_mul_of_pos_left (maxForwardJumps + 1) (show 0 < uMax + 1 by omega)
    show maxForwardJumps < 2 ^ w; omega
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  let P0 : Env (S := atomicSig ℓ Pt) [.prod .nat (.prod .nat (.tbl .bool))] → Prop := fun ρ =>
    (envHd ρ).1 ≤ u * (maxForwardJumps + 1) ∧ (envHd ρ).2.1 ≤ (u + 1) * (maxForwardJumps + 1) ∧
    (∀ idx, (envHd ρ).2.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
  let P1 : Env (S := atomicSig ℓ Pt) [.nat, .prod .nat (.prod .nat (.tbl .bool))] → Prop := fun ρ =>
    P0 (envTl ρ) ∧ envHd ρ ≤ (u + 1) * (maxForwardJumps + 1)
  let initE : Expr FOps [.nat, .prod .nat (.prod .nat (.tbl .bool))] (.prod .nat (.tbl .bool)) :=
    .pair (.add (.fst (.var (.succ .zero))) (.nat 1)) (.snd (.snd (.var (.succ .zero))))
  let bodyE : Expr FOps [.prod .nat (.tbl .bool), .nat, .prod .nat (.prod .nat (.tbl .bool))]
      (.prod .nat (.tbl .bool)) :=
    .ite (.lt (.fst (.var .zero)) (.var (.succ .zero)))
      (.pair (.add (.fst (.var .zero)) (.nat 1)) (.tset (.snd (.var .zero)) (.fst (.var .zero)) (.bool true)))
      (.var .zero)
  have hStep1 : SOF P0 (LRe (.fst (.snd (.var .zero)))) (fun _ iV => iV ≤ (u + 1) * (maxForwardJumps + 1)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.2.1
  have hInit : SOF P1 (LRe initE)
      (fun _ (acc : ℕ × (ℕ → Bool)) => ∀ idx, acc.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 :=
    SessOK.liftRe_ret (B := 0) initE (liftQFree_of_noOpsB _ rfl)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨⟨iB, _, _⟩, _⟩⟩
        have hiB : iB + 1 ≤ (u + 1) * (maxForwardJumps + 1) :=
          (Nat.add_le_add hp.1.1 (Nat.le_add_left 1 maxForwardJumps)).trans (Nat.succ_mul u _).symm.le
        exact ⟨⟨trivial, h1w, lt_of_le_of_lt hiB hLimFit⟩, trivial⟩)
      (fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2.2)
      (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  have hBody : ∀ _ < maxForwardJumps,
      SOF (fun ρ : Env (S := atomicSig ℓ Pt) [.prod .nat (.tbl .bool), .nat, .prod .nat (.prod .nat (.tbl .bool))] =>
          P1 (envTl ρ) ∧ ∀ idx, (envHd ρ).2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
        (LRc (.ret bodyE)) (fun _ acc => ∀ idx, acc.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 := fun _ _ =>
    SessOK.liftRe_ret (B := 0) bodyE (liftQFree_of_noOpsB _ rfl)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨⟨idx, acc⟩, _ | ⟨iV, _⟩⟩; refine ⟨⟨trivial, trivial⟩, ?_⟩
        change if decide (idx < iV) = true then _ else True; split_ifs with hlt
        exact ⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt (lt_of_lt_of_le (of_decide_eq_true hlt) hp.1.2)) hLimFit⟩,
          ⟨trivial, trivial, trivial⟩⟩)
      (fun ρ hp _ kIdx hj => by
        rcases ρ with _ | ⟨⟨idx, acc⟩, _ | ⟨iV, _⟩⟩
        change (if decide (idx < iV) then (idx + 1, fun x => if x = idx then true else acc x)
          else (idx, acc)).2 kIdx = true at hj
        split_ifs at hj with hlt
        · dsimp only at hj; split_ifs at hj with hjeq
          · rw [hjeq]; exact le_of_lt (lt_of_lt_of_le (of_decide_eq_true hlt) hp.1.2)
          · exact hp.2 kIdx hj
        · exact hp.2 kIdx hj)
      (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  have hIter := SessOK.liftRe_iter_any (n := maxForwardJumps) initE
    (fun _ _ (acc : ℕ × (ℕ → Bool)) => ∀ idx, acc.2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
    hSkipFit hInit hBody
  have hOut : SOF (fun ρ : Env (S := atomicSig ℓ Pt) [.prod .nat (.tbl .bool), .nat, .prod .nat (.prod .nat (.tbl .bool))] =>
        P1 (envTl ρ) ∧ ∀ idx, (envHd ρ).2 idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1))
      (LRe (.snd (.var .zero))) (fun _ out => ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.2
  have hEq : liftFsCoinComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp M0 (prependNewSkippedBody (Γ := []) Ae ChG 1 1 maxForwardJumps)) =
      .bind (.ret (.fst (.snd (.var .zero))))
        (.bind (.iter maxForwardJumps initE (.ret bodyE)) (.ret (.snd (.var .zero)))) := rfl
  rw [hEq]
  exact (SessOK.liftRe_bind (Qb := fun _ (out : (Ty.tbl (S := atomicSig ℓ Pt) .bool).denote) =>
      ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) hStep1
    ((SessOK.liftRe_bind (Qb := fun _ (out : (Ty.tbl (S := atomicSig ℓ Pt) .bool).denote) =>
      ∀ idx, out idx = true → idx ≤ (u + 1) * (maxForwardJumps + 1)) hIter hOut).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by simp only [Nat.mul_zero, Nat.add_zero]; exact le_rfl))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-! #### 2. `prgGenOp`, Base Sampler Helpers, `KcSlotInv`, `genStepKcBody`, & `genUpToBody` -/

abbrev HybSrcTy (ℓ : ℕ) (Pt : Type) : Type :=
  Ty (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)

abbrev HybSrcOps (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] (C : Crypto)
    (encT : Pt → PublicKey) (idOf : Party → IdentityKey) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps
      (S := fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs)) (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps
      (S := fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))

theorem SessOK.liftRe_ret_noOps {ιW : Type} {W : OracleSpec ιW}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {e : Expr FOps Γ t}
    (hno : noOpsB e = true) (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ret e)) Q 0 :=
  SessOK.liftRe_ret (B := 0) e (liftQFree_of_noOpsB e hno) hfit hQ
    fun ρ _ _ => exprWork_zero_of_noOpsB e hno ρ

theorem multiMacroBundle_noMLoops {Γ : List (HybSrcTy ℓ Pt)} {t : HybSrcTy ℓ Pt}
    (c : Comp (HybSrcOps ℓ Pt C encT idOf) _ Γ t) (hc : noMLoopsB c = true) :
    noMLoopsB (liftFsSlotComp (Dh := Dh) (encPt := encPt) (lam := lam)
      (compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf) c)) = true := by
  rw [noMLoopsB_liftFsSlotComp,
    noMLoopsB_compilePureComp (multiMacroBundle (Pt := Pt) C ℓ encT idOf)
      (fun | .inl () | .inr .bool | .inr (.index _) | .inr (.base true) | .inr (.base false) => rfl)
      (fun | .enc | .dec => rfl)]
  exact hc

omit [BitCodec Pt] [SampleableType Pt] in
theorem noOpsB_liftFsExpr_compilePureExpr {S₁ : Sig} {O₁ : Ops S₁}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (he : noOpsB e = true) :
    noOpsB (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M e)) = true := by
  rw [noOpsB_liftFsExpr]; exact noOpsB_compilePureExpr M e he

omit [BitCodec Pt] [SampleableType Pt] in
theorem pureBoundE_liftFsExpr_compilePureExpr {S₁ : Sig} {O₁ : Ops S₁}
    {ι : Type} {T : OracleSpec.{0, 0} ι} {I₁ : Iface S₁ T} {I₂ : Iface (atomicSig ℓ Pt) T}
    (M : PureMacroBundle O₁ (atomicFsOps ℓ Pt C encT) I₁ I₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) {m : ℕ} (he : pureBoundE e = some m) :
    pureBoundE (liftFsExpr (Dh := Dh) (encPt := encPt) (lam := lam) (compilePureExpr M e)) = some m := by
  rw [pureBoundE_liftFsExpr]; exact pureBoundE_compilePureExpr M e he

abbrev HybKcAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) := .prod .nat (.tbl (.opt BV256))

abbrev HybSlotAtomTy (ℓ : ℕ) (Pt : Type) : Ty (atomicSig ℓ Pt) :=
  .sum .unit (.sum BV256 (.prod .nat (.prod BV256 BV256)))

@[expose] def KcSlotInv (K lim : ℕ)
    (ks : ((HybKcAtomTy ℓ Pt).prod (HybSlotAtomTy ℓ Pt)).denote) : Prop :=
  ks.1.1 ≤ lim ∧ (∀ i mk, ks.1.2 i = some mk → Sat (aEnc ℓ Pt) BV256 (K + 2, K) mk) ∧
  (match ks.2 with
    | .inl _ => True
    | .inr (.inl w0) => Sat (aEnc ℓ Pt) BV256 (K + 2, K) w0
    | .inr (.inr (pos, w', mk)) =>
      pos ≤ lim ∧ Sat (aEnc ℓ Pt) BV256 (K + 2, K) w' ∧ Sat (aEnc ℓ Pt) BV256 (K + 2, K) mk)

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem kcSlotInv_of_hybSessInv {K u lim maxNat : ℕ} (hlim : u * (maxForwardJumps + 1) ≤ lim)
    {s : (hybSessStTy ℓ Pt).denote} (hs : HybSessInv K u maxNat s) :
    KcSlotInv (ℓ := ℓ) (Pt := Pt) K lim (s.1.2.2.1, s.2) := by
  rcases s with ⟨hs1, _ | w0 | ⟨pos, w', mk⟩⟩
  · exact ⟨hs.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.1, trivial⟩
  · exact ⟨hs.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.2.2.2.2.2⟩
  · exact ⟨hs.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.1,
      hs.2.2.2.2.2.2.2.2.2.2.2.1.trans hlim, hs.2.2.2.2.2.2.2.2.2.2.2.2⟩

@[expose] def prgGenOpBudget (capK : ℕ) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  aWorkL (Γ := [.prod .nat BV256]) w (RH(capK, opW)) (.cons (maxWNat w, (capK + 2, capK)) .nil)
    (liftFsExpr (chainGenExpr ℓ Pt C encT (.snd (.var .zero))))

theorem prgGenOp_sessOK_le {capK uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Bprg : ℕ, ShieldLe Bprg (prgGenOpBudget (w := w) capK opW) ∧
      SOF (fun ρ : Env [.prod .nat BV256] => SatBV(capK) (envHd ρ).2)
        (LRe (liftFsExpr (hybOpMacro (Pt := Pt) C ℓ encT idOf (.inl ()))))
        (fun _ p => SatBV(capK) p.1 ∧ SatBV(capK) p.2) Bprg := by
  obtain ⟨Bprg, hB_le, h0⟩ := SessOK.opaqueB_le
    (liftReE_sound (I := I0) (A := Af) (Wd := Wdf) (RH(capK, opW)) hHK
      (liftFsExpr (chainGenExpr ℓ Pt C encT (Γ := [.prod .nat BV256]) (.snd (.var .zero))))
      (.cons (maxWNat w, (capK + 2, capK)) .nil)
      ⟨trivial, ⟨⟨⟨trivial, ⟨trivial, fit_bytesLit hBK opW 1 _ (by simp) (by decide)⟩⟩, trivial⟩,
        ⟨⟨trivial, ⟨trivial, fit_bytesLit hBK opW 1 _ (by simp) (by decide)⟩⟩, trivial⟩⟩⟩)
  exact ⟨Bprg, ⟨hB_le⟩, LiftReTabledSOK.SessOK.conseqF h0
    (fun ρ hp hρ => by rcases ρ with _ | ⟨x, _ | _⟩; exact ⟨⟨le_maxWNat_of_fits hρ.1.1, hp⟩, trivial⟩)
    (fun _ _ _ _ hy => hy) le_rfl⟩

private theorem hybSampBv256_base {Δ : List (Ty (atomicSig ℓ Pt))}
    {capK Bbool Bs128 Bs256 : ℕ} (hKlo : 9 * ℓ + 4096 ≤ capK)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) (P : Env Δ → Prop) :
    SOF P (LRc (.bind (.ret .unit) (Comp.sample (I := withAtomicSmp I0) (UniformSamplerTag.base .bv256) .unit)))
      (fun _ y => SatBV(capK) y) Bs256 :=
  (SessOK.liftRe_bind (Qb := fun _ y => SatBV(capK) y)
    (SessOK.liftRe_ret_pure (Q := fun _ _ => True) _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
    (SessOK.liftRe_sample_bv256 (Be := 0) (Bs := Bs256) .unit rfl
      (fun _ _ _ => ⟨by simp [exprFitsW], Nat.zero_le _, hS.w256⟩)
      (fun _ _ _ y hy => ⟨hS.fit256 y hy, sat_bv256 (by omega) y⟩))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem hybSampBv256_false_real_sessOK {Γ : List (HybSrcTy ℓ Pt)}
    {capK Bbool Bs128 Bs256 : ℕ} (hKlo : 9 * ℓ + 4096 ≤ capK)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop) :
    SOF P (LRc (liftFsCoinComp (compilePureComp M0 (Comp.sample (Γ := Γ) (Sum.inr (.base false)) .unit))))
      (fun _ y => SatBV(capK) y) Bs256 :=
  hybSampBv256_base hKlo hS P

private theorem hybSampBv256_true_real_sessOK {Γ : List (HybSrcTy ℓ Pt)}
    {capK Bbool Bs128 Bs256 : ℕ} (hKlo : 9 * ℓ + 4096 ≤ capK)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256)
    (P : Env (mapPureCtx (hybBaseTy (Pt := Pt) (ℓ := ℓ)) Γ) → Prop) :
    SOF P (LRc (liftFsCoinComp (compilePureComp M0 (Comp.sample (Γ := Γ) (Sum.inr (.base true)) .unit))))
      (fun _ y => SatBV(capK) y) Bs256 :=
  hybSampBv256_base hKlo hS P

@[expose] def genStepKcBudget (capK Bs256 : ℕ) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  Bs256 + prgGenOpBudget (w := w) capK opW

@[expose] def genUpToBudget (capK Bs256 : ℕ) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  (maxForwardJumps + 1) * genStepKcBudget (w := w) capK Bs256 opW

theorem env_cons_eta {S : Sig} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ = .cons (envHd ρ) (envTl ρ) := by
  cases ρ with | cons _ _ => rfl

private theorem genStepKcBody_real_sessOK_le {capK lim uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hlimFit : Fits w lim) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bstep : ℕ, ShieldLe Bstep (genStepKcBudget (w := w) capK Bs256 opW) ∧
      SOF (fun ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
            .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
          (envHd ρ).1.1 < lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ))
        (LRc (liftFsCoinComp (compilePureComp M0 (genStepKcBody (Γ := [.prod .nat stTy]) Ae ChG 1 1))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bstep := by
  have hKlo := hBK.2.1
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨Bprg, hBprg_le, hPrg⟩ := prgGenOp_sessOK_le (idOf := idOf) hBK opW hHK
  let Src0 : List (HybSrcTy ℓ Pt) := [.prod kcTy slotTy, .prod .nat .nat, .prod .nat stTy]
  let OutSrc : HybSrcTy ℓ Pt := .prod kcTy slotTy
  let RestSrc : HybSrcTy ℓ Pt := .sum (bt .ss) (.prod .nat (.prod (bt .ss) (bt .rs)))
  let MatElemSrc : HybSrcTy ℓ Pt := .prod .nat (.prod (bt .ss) (bt .rs))
  let P0 : Env [Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt), .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop :=
    fun ρ => (envHd ρ).1.1 < lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ)
  have hAppendInv : ∀ (kc : (HybKcAtomTy ℓ Pt).denote) (mk : BitVec 256), kc.1 < lim →
      (∀ i m, kc.2 i = some m → SatBV(capK) m) → SatBV(capK) mk →
      (kc.1 + 1 ≤ lim ∧ ∀ i m, (if i = kc.1 then some mk else kc.2 i) = some m → SatBV(capK) m) := by
    intro kc mk hlt htbl hmk; refine ⟨Nat.succ_le_of_lt hlt, fun i m hi => ?_⟩
    split_ifs at hi
    · cases hi; exact hmk
    · exact htbl i m hi
  have hPrgAppend : ∀ {aS : HybSrcTy ℓ Pt}
      {P' : Env (mapPureCtx (M0).baseTy (bt .ss :: aS :: Src0)) → Prop},
      (∀ ρ, P' ρ → P0 (envTl (envTl ρ)) ∧ SatBV(capK) (envHd ρ)) →
      SOF P' (LRc (liftFsCoinComp (compilePureComp M0 (Comp.ret (Γ := bt .ss :: aS :: Src0) (t := OutSrc)
        (.letE (prgGenE Ae ChG 1 1 (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero)))
          (.pair (appendKcE (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.inr (.inl (.fst (.var .zero))))))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bprg := by
    intro aS P' hP'
    have hPrgC : SOF P' (LRe (liftFsExpr (compilePureExpr M0
        (prgGenE (Γ := bt .ss :: aS :: Src0) Ae ChG 1 1
          (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero))))))
        (fun _ p => SatBV(capK) p.1 ∧ SatBV(capK) p.2) Bprg :=
      SessOK.liftPureOp M0 (Γ := bt .ss :: aS :: Src0) (.inl ())
        (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero)) hPrg
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by rw [env_cons_eta ρ]; exact (hP' ρ hp).2)
        (fun _ _ _ _ _ hy => hy) (Nat.zero_add Bprg).le
    have hLetB : SOF (fun ρ : Env (mapPureCtx (M0).baseTy (.prod (bt .ss) (bt .rs) :: bt .ss :: aS :: Src0)) =>
          P' (envTl ρ) ∧ (SatBV(capK) (envHd ρ).1 ∧ SatBV(capK) (envHd ρ).2))
        (LRe (liftFsExpr (compilePureExpr M0
          (Expr.pair (Γ := .prod (bt .ss) (bt .rs) :: bt .ss :: aS :: Src0) (u := (slotTy : HybSrcTy ℓ Pt))
            (appendKcE (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.inr (.inl (.fst (.var .zero))))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') 0 :=
      SessOK.liftRe_ret_noOps rfl
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt (hP' _ hp.1).1.1) hlimFit⟩,
            ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨wk, _ | ⟨_, _ | ⟨_, _ | ⟨ks, _⟩⟩⟩⟩
          have hp0 := (hP' _ hp.1).1
          obtain ⟨h1, h2⟩ := hAppendInv ks.1 wk.2 hp0.1 hp0.2.2.1 hp.2.2; exact ⟨h1, h2, hp.2.1⟩)
    exact (SessOK.liftReE_letE (Q := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      _ _ hPrgC hLetB).conseq (B' := Bprg) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bprg).le
  let PUnk : Env [.unit, Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
      .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop :=
    fun ρ => P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inl (envHd ρ)
  have hUnkT : SOF (fun ρ => PUnk ρ ∧ True) (LRc (liftFsCoinComp (compilePureComp M0
      (Comp.bind (Γ := .unit :: Src0) (u := OutSrc) (Comp.sample (Sum.inr (.base false)) .unit)
        (.ret (.pair (appendKcE (Γ := bt .rs :: .unit :: Src0) (.fst (.var (.succ (.succ .zero)))) (.var .zero))
          (.inl .unit))))))) (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bs256 :=
    (SessOK.liftRe_bind (Qb := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      (hybSampBv256_false_real_sessOK (Γ := .unit :: Src0) hKlo hS _)
      (SessOK.liftRe_ret_noOps rfl
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
          exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1) hlimFit⟩,
            ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨K0, _ | ⟨_, _ | ⟨ks, _⟩⟩⟩
          obtain ⟨h1, h2⟩ := hAppendInv ks.1 K0 hp.1.1.1.1 hp.1.1.1.2.2.1 hp.2; exact ⟨h1, h2, trivial⟩))).conseq
      (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs256).le
  have hUnkF : SOF (fun ρ => PUnk ρ ∧ True) (LRc (liftFsCoinComp (compilePureComp M0
      (Comp.bind (Γ := .unit :: Src0) (u := OutSrc) (Comp.sample (Sum.inr (.base true)) .unit)
        (.ret (.letE (prgGenE Ae ChG 1 1 (.pair (.fst (.fst (.var (.succ (.succ .zero))))) (.var .zero)))
          (.pair (appendKcE (.fst (.var (.succ (.succ (.succ .zero))))) (.snd (.var .zero)))
            (.inr (.inl (.fst (.var .zero)))))))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') (Bs256 + Bprg) :=
    SessOK.liftRe_bind (Qb := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      (hybSampBv256_true_real_sessOK (Γ := .unit :: Src0) hKlo hS _)
      (hPrgAppend (aS := .unit) fun _ hp => ⟨hp.1.1.1, hp.2⟩)
  have hUnk := (SessOK.liftRe_ite_any (liftFsExpr (compilePureExpr M0 (Expr.lt (Γ := .unit :: Src0)
        (.fst (.fst (.var (.succ .zero)))) (.snd (.var (.succ (.succ .zero))))))) (Qb := fun _ _ => True)
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial) hUnkT hUnkF).conseq
    (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
    (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, le_rfl⟩)
  let PRest : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
      .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop :=
    fun ρ => P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inr (envHd ρ)
  let PSeed : Env [BV256, Ty.sum BV256 (.prod .nat (.prod BV256 BV256)),
      Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt), .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop :=
    fun ρ => PRest (envTl ρ) ∧ envHd (envTl ρ) = .inl (envHd ρ)
  have hSeed := (hPrgAppend (aS := RestSrc) (P' := PSeed) fun ρ hp => by
      have hks2 := hp.1.1.2.2.2; rw [hp.1.2.trans (congrArg Sum.inr hp.2)] at hks2; exact ⟨hp.1.1, hks2⟩).conseq
    (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h) (Nat.le_add_left Bprg Bs256)
  let PMat : Env [Ty.prod .nat (.prod BV256 BV256), Ty.sum BV256 (.prod .nat (.prod BV256 BV256)),
      Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt), .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop :=
    fun ρ => PRest (envTl ρ) ∧ envHd (envTl ρ) = .inr (envHd ρ)
  have hMatT : SOF (fun ρ => PMat ρ ∧ True) (LRc (liftFsCoinComp (compilePureComp M0
      (Comp.bind (Γ := MatElemSrc :: RestSrc :: Src0) (u := OutSrc) (Comp.sample (Sum.inr (.base false)) .unit)
        (.ret (.pair (appendKcE (Γ := bt .rs :: MatElemSrc :: RestSrc :: Src0)
            (.fst (.var (.succ (.succ (.succ .zero))))) (.var .zero))
          (.inr (.inr (.var (.succ .zero))))))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bs256 :=
    (SessOK.liftRe_bind (Qb := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      (hybSampBv256_false_real_sessOK (Γ := MatElemSrc :: RestSrc :: Src0) hKlo hS _)
      (SessOK.liftRe_ret_noOps rfl
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩
          exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1.1) hlimFit⟩,
            ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨K0, _ | ⟨pm, _ | ⟨_, _ | ⟨ks, _⟩⟩⟩⟩
          obtain ⟨h1, h2⟩ := hAppendInv ks.1 K0 hp.1.1.1.1.1 hp.1.1.1.1.2.2.1 hp.2
          have hks2 := hp.1.1.1.1.2.2.2; rw [hp.1.1.1.2.trans (congrArg Sum.inr hp.1.1.2)] at hks2
          exact ⟨h1, h2, hks2⟩))).conseq
      (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bs256).le
  have hMatF : SOF (fun ρ => PMat ρ ∧ True) (LRc (liftFsCoinComp (compilePureComp M0
      (Comp.ret (Γ := MatElemSrc :: RestSrc :: Src0) (t := OutSrc)
        (.pair (appendKcE (.fst (.var (.succ (.succ .zero)))) (.snd (.snd (.var .zero))))
          (.inr (.inl (.fst (.snd (.var .zero))))))))))
      (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') 0 :=
    SessOK.liftRe_ret_noOps rfl
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
        exact ⟨⟨⟨trivial, h1w, lt_of_le_of_lt (Nat.succ_le_of_lt hp.1.1.1.1) hlimFit⟩,
          ⟨trivial, trivial, trivial⟩⟩, trivial⟩)
      (fun ρ hp _ => by
        rcases ρ with _ | ⟨pm, _ | ⟨_, _ | ⟨ks, _⟩⟩⟩
        have hks2 := hp.1.1.1.2.2.2; rw [hp.1.1.2.trans (congrArg Sum.inr hp.1.2)] at hks2
        obtain ⟨h1, h2⟩ := hAppendInv ks.1 pm.2.2 hp.1.1.1.1 hp.1.1.1.2.2.1 hks2.2.2
        exact ⟨h1, h2, hks2.2.1⟩)
  have hMat := (SessOK.liftRe_ite_any (liftFsExpr (compilePureExpr M0
      (Expr.lt (Γ := MatElemSrc :: RestSrc :: Src0) (.fst (.fst (.var (.succ (.succ .zero))))) (.fst (.var .zero)))))
    (Qb := fun _ _ => True) (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial) hMatT hMatF).conseq
    (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
    (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.zero_le _⟩)
  have hRest := (SessOK.liftRe_caseSum_any (.var .zero : Expr FOps
      [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
        .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] _)
    (Qe := fun ρ s1 => envHd ρ = s1) (Q := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ => by rw [env_cons_eta ρ]; rfl)
    hSeed hMat).conseq (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
    (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)
  exact ⟨Bs256 + Bprg, ⟨Nat.add_le_add le_rfl hBprg_le.out⟩,
    (SessOK.liftRe_caseSum_any (.snd (.var .zero) : Expr FOps
        [Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt), .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]
        (HybSlotAtomTy ℓ Pt))
      (Qe := fun (ρ : Env [Ty.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
          .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]) sl => (envHd ρ).2 = sl)
      (Q := fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks')
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ => by rw [env_cons_eta ρ]; rfl)
      hUnk hRest).conseq (B' := Bs256 + Bprg) (fun _ h => h) (fun _ _ _ h => h)
      (by rw [Nat.zero_add]; exact Nat.max_le.mpr ⟨le_rfl, le_rfl⟩)⟩

/-! #### 3. `genUpToBody` (`real`), `liftReE` Helpers, & `corruptSender` Subroutines -/

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem hybSessInv_of_withKc {K u u' maxNat : ℕ} (hu : u ≤ u')
    {s : (hybSessStTy ℓ Pt).denote} {kc' : (HybKcAtomTy ℓ Pt).denote}
    {slot' : (HybSlotAtomTy ℓ Pt).denote} (hs : HybSessInv K u maxNat s)
    (hks : KcSlotInv (ℓ := ℓ) (Pt := Pt) K (u' * (maxForwardJumps + 1)) (kc', slot')) :
    HybSessInv K u' maxNat ((s.1.1, (s.1.2.1, (kc', s.1.2.2.2))), slot') := by
  have hlim : u * (maxForwardJumps + 1) ≤ u' * (maxForwardJumps + 1) := Nat.mul_le_mul_right _ hu
  rcases hs with ⟨h1, h2, h3, _, h5, h6, h7, h8, h9, _, h11, _⟩
  exact ⟨h1.trans hu, fun c hc => (h2 c hc).trans hu, h3.trans hlim, hks.1,
    fun idx hsk => (h5 idx hsk).trans hlim, h6.trans hu, h7.trans hu,
    fun r hr => let ⟨r1, r2, r3, r4, r5⟩ := h8 r hr; ⟨r1.trans hu, r2.trans hu, r3, r4, r5⟩,
    fun c hc => (h9 c hc).trans hu, hks.2.1, h11, hks.2.2⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem HybSessInv.mono {K u u' maxNat : ℕ} (hu : u ≤ u')
    {s : (hybSessStTy ℓ Pt).denote} (hs : HybSessInv K u maxNat s) : HybSessInv K u' maxNat s :=
  hybSessInv_of_withKc hu hs (kcSlotInv_of_hybSessInv (Nat.mul_le_mul_right _ hu) hs)

theorem genUpToBody_real_sessOK_le {capK lim uMax jPos qR j Bbool Bs128 Bs256 : ℕ}
    (hlimFit : Fits w lim) (hjPos : Fits w jPos)
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bgen : ℕ, ShieldLe Bgen (genUpToBudget (w := w) capK Bs256 opW) ∧
      SOF (fun ρ : Env [.prod .nat (hybSessStTy ℓ Pt)] =>
          (envHd ρ).1 ≤ lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ((envHd ρ).2.1.2.2.1, (envHd ρ).2.2))
        (LRc (liftFsCoinComp (compilePureComp M0 (genUpToBody (Γ := []) Ae ChG 1 1 maxForwardJumps jPos))))
        (fun ρ s' => s'.1.1 = (envHd ρ).2.1.1 ∧ s'.1.2.1 = (envHd ρ).2.1.2.1 ∧
          s'.1.2.2.2 = (envHd ρ).2.1.2.2.2 ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (s'.1.2.2.1, s'.2)) Bgen := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have hIterFit : Fits w (maxForwardJumps + 1) := by
    have := Nat.le_mul_of_pos_left (maxForwardJumps + 1) (show 0 < uMax + 1 by omega)
    show maxForwardJumps + 1 < 2 ^ w; omega
  obtain ⟨Bstep, hBstep_le, hStep0⟩ := genStepKcBody_real_sessOK_le (idOf := idOf) hlimFit hBK opW hHK hS
  let P0 : Env [.prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    (envHd ρ).1 ≤ lim ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ((envHd ρ).2.1.2.2.1, (envHd ρ).2.2)
  let P1 : Env [.prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] → Prop := fun ρ =>
    P0 (envTl ρ) ∧ (envHd ρ).1 ≤ lim
  have hHead : SOF P0 (LRc (.ret (.pair (.fst (.var .zero)) (.nat jPos)))) (fun _ tj => tj.1 ≤ lim) 0 :=
    SessOK.liftRe_ret (B := 0) _ (liftQFree_of_noOpsB _ rfl) (fun _ _ _ => ⟨trivial, hjPos⟩)
      (fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.1) (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  let initKsE : Expr FOps [.prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]
      (.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt)) :=
    .pair (.pair (.fst (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))
        (.snd (.fst (.snd (.snd (.fst (.snd (.var (.succ .zero))))))))) (.snd (.snd (.var (.succ .zero))))
  have hInitKs : SOF P1 (LRe initKsE) (fun _ ks => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hp.1.2
  have hIterBody : ∀ _ < maxForwardJumps + 1,
      SOF (fun ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
            .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
          P1 (envTl ρ) ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ))
        (LRc (liftFsCoinComp (compilePureComp M0
          (Comp.ite (Γ := (.prod kcTy slotTy :: .prod .nat .nat :: [.prod .nat stTy] : List (HybSrcTy ℓ Pt)))
            (.lt (.fst (.fst (.var .zero))) (.fst (.var (.succ .zero)))) (genStepKcBody Ae ChG 1 1)
            (.ret (.var .zero))))))
        (fun _ ks' => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks') Bstep := fun _ _ =>
    (SessOK.liftRe_ite_any _
      (Qb := fun (ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
          .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)]) b => b = true → (envHd ρ).1.1 < lim)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ hb => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact lt_of_lt_of_le (of_decide_eq_true hb) hp.1.2)
      (hStep0.conseq (fun _ hp => ⟨hp.2 rfl, hp.1.2⟩) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.1.2)).conseq
      (B' := Bstep) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hIter := (SessOK.liftRe_iter_any (n := maxForwardJumps + 1) initKsE
    (fun _ _ ks => KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim ks) hIterFit hInitKs hIterBody).conseq
    (B' := (maxForwardJumps + 1) * Bstep) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hRetOut : SOF (fun ρ : Env [.prod (HybKcAtomTy ℓ Pt) (HybSlotAtomTy ℓ Pt),
        .prod .nat .nat, .prod .nat (hybSessStTy ℓ Pt)] =>
        P1 (envTl ρ) ∧ KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (envHd ρ))
      (LRc (liftFsCoinComp (compilePureComp M0
        (Comp.ret (Γ := (.prod kcTy slotTy :: .prod .nat .nat :: [.prod .nat stTy] : List (HybSrcTy ℓ Pt)))
          (t := (stTy : HybSrcTy ℓ Pt))
          (.pair (withKcE (.fst (.snd (.var (.succ (.succ .zero))))) (.fst (.var .zero))) (.snd (.var .zero)))))))
      (fun ρ (s' : (hybSessStTy ℓ Pt).denote) =>
        s'.1.1 = (envHd (envTl (envTl ρ))).2.1.1 ∧ s'.1.2.1 = (envHd (envTl (envTl ρ))).2.1.2.1 ∧
        s'.1.2.2.2 = (envHd (envTl (envTl ρ))).2.1.2.2.2 ∧
        KcSlotInv (ℓ := ℓ) (Pt := Pt) capK lim (s'.1.2.2.1, s'.2)) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨rfl, rfl, rfl, hp.2⟩
  exact ⟨(maxForwardJumps + 1) * Bstep, ⟨Nat.mul_le_mul_left _ hBstep_le.out⟩,
    (SessOK.liftRe_bind hHead ((SessOK.liftRe_bind hIter hRetOut).conseq
      (B' := (maxForwardJumps + 1) * Bstep) (fun _ h => h) (fun _ _ _ h => h) (by omega))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

theorem SessOK.liftReE_fst {Δ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Q : Env Δ → a.denote → Prop} {B : ℕ}
    (e : Expr FOps Δ (.prod a b)) (he : SOF P (LRe e) (fun ρ p => Q ρ p.1) B) :
    SOF P (LRe (.fst e)) Q B := by
  by_cases hqe : LiftQFree (W := FsG Pt ℓ) C K Dh encPt encT decT lam e
  · rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 (.fst e) hqe]
    have he' : SOF P (.ret (liftReX C K Dh encPt encT decT lam e)) (fun ρ p => Q ρ p.1) B := by
      unfold liftReE at he; rwa [liftReC_ret_of_qFree C K Dh encPt encT decT lam I0 hw0 e hqe] at he
    exact SessOK.ret Af Wdf (fun ρ hp hρ => (SessOK.ret_dest he' ρ hp hρ).1)
      (fun ρ hp hρ => (SessOK.ret_dest he' ρ hp hρ).2.2) (fun ρ hp hρ => (SessOK.ret_dest he' ρ hp hρ).2.1)
  · have hqf' : Computational.Proofs.ReductionDsl.OpQuery.qFree
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (Fig8Compile.inlOpsE (Fig8Compile.inlOpsE e)).fst = false := Bool.eq_false_iff.mpr hqe
    have h1 : Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I0)
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0) (.ret (liftReX C K Dh encPt encT decT lam (.fst e))) =
        .bind (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0) (liftReX C K Dh encPt encT decT lam e))
          (.ret (.fst (.var .zero))) := by
      change Computational.Proofs.ReductionDsl.OpQuery.guardQ _ _ _ = _
      dsimp only [Computational.Proofs.ReductionDsl.OpQuery.guardQ]; rw [hqf']; rfl
    have hEq : LRe (.fst e) = .bind (LRe e) (.ret (.fst (.var .zero))) := (dropReSamp_eq I0 hw0 h1 _).trans rfl
    rw [hEq]
    exact (SessOK.bind he (SessOK.ret Af Wdf (e := .fst (.var .zero)) (B := 0) (fun _ _ _ => trivial)
      (fun ρ' hp _ => by cases ρ' with | cons _ _ => exact hp.2) (fun _ _ _ => Nat.zero_le _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem SessOK.liftReE_ite_notQFree {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Qc : Env Δ → Bool → Prop} {Q : Env Δ → t.denote → Prop} {Bc Ba Bb : ℕ}
    (c : Expr FOps Δ .bool) (ea eb : Expr FOps Δ t)
    (hqf : LiftReExprSOK.exprFig8QFree (.ite c ea eb) = false)
    (hc : SOF P (LRe c) Qc Bc) (ha : SOF (fun ρ => P ρ ∧ Qc ρ true) (LRe ea) Q Ba)
    (hb : SOF (fun ρ => P ρ ∧ Qc ρ false) (LRe eb) Q Bb) :
    SOF P (LRe (.ite c ea eb)) Q (Bc + max Ba Bb) := by
  have hqf' : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.ite c ea eb)) = false := by
    rw [LiftReExprSOK.qFree_liftReX_eq]; exact hqf
  have h1 : Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I0)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
        (Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0) (.ret (liftReX C K Dh encPt encT decT lam (.ite c ea eb))) =
      .bind (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
          (Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0) (liftReX C K Dh encPt encT decT lam c))
        (.ite (.var .zero)
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
            (Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0) (liftReX C K Dh encPt encT decT lam ea)).wk1
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I0)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ (FsG Pt ℓ))
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam)
            (Fig8Compile.ptStbl ℓ Pt (FsG Pt ℓ) I0) (liftReX C K Dh encPt encT decT lam eb)).wk1) := by
    change Computational.Proofs.ReductionDsl.OpQuery.guardQ _ _ _ = _
    dsimp only [Computational.Proofs.ReductionDsl.OpQuery.guardQ]
    change (if Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam (.ite c ea eb)) = true then _ else _) = _
    rw [hqf']; rfl
  have hEq : LRe (.ite c ea eb) = .bind (LRe c) (.ite (.var .zero) (LRe ea).wk1 (LRe eb).wk1) := by
    refine (dropReSamp_eq I0 hw0 h1 _).trans ?_
    dsimp only [Fig8Compile.dropSamplePtC, Compile.ReSamp.reSampC]; congr 1; congr 1
    · exact LiftReTabledSOK.liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
    · exact LiftReTabledSOK.liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
  rw [hEq]
  have ha' := (LiftReTabledSOK.SessOK.wk1 ha).conseq
    (P' := fun ρ' : Env (.bool :: Δ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧
      (Expr.var (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Var.zero).eval ρ' = true)
    (fun ρ' hp => by cases ρ' with | cons _ _ => cases hp.2; exact hp.1) (fun _ _ _ hy => hy) (Nat.le_max_left Ba Bb)
  have hb' := (LiftReTabledSOK.SessOK.wk1 hb).conseq
    (P' := fun ρ' : Env (.bool :: Δ) => (P (envTl ρ') ∧ Qc (envTl ρ') (envHd ρ')) ∧
      (Expr.var (O := atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Var.zero).eval ρ' = false)
    (fun ρ' hp => by cases ρ' with | cons _ _ => cases hp.2; exact hp.1) (fun _ _ _ hy => hy) (Nat.le_max_right Ba Bb)
  exact (SessOK.bind (Qb := Q) hc (SessOK.ite (b := .var .zero) (Bb := 0) (Bbody := max Ba Bb)
    (fun _ _ _ => ⟨trivial, Nat.zero_le _⟩) ha' hb')).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem revealBody_real_sessOK_le {capK u Bbool Bs128 Bs256 : ℕ}
    (hKlo : 9 * ℓ + 4096 ≤ capK) (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    SOF (fun ρ : Env [hybSessStTy ℓ Pt] => HInv(capK, u) (envHd ρ))
      (LRc (liftFsCoinComp (compilePureComp M0 (revealBody (Γ := []) Ae ChG 1 1))))
      (fun ρ ws => SatBV(capK) ws.1 ∧ ws.2.1 = (envHd ρ).1 ∧ HInv(capK, u) ws.2) Bs256 := by
  let OutSrc : HybSrcTy ℓ Pt := Ty.prod (bt .ss) stTy
  let RestSrc : HybSrcTy ℓ Pt := Ty.sum (bt .ss) (.prod .nat (.prod (bt .ss) (bt .rs)))
  let MatElemSrc : HybSrcTy ℓ Pt := Ty.prod .nat (.prod (bt .ss) (bt .rs))
  let P0 : Env [hybSessStTy ℓ Pt] → Prop := fun ρ => HInv(capK, u) (envHd ρ)
  have hSetSeed : ∀ (s : (hybSessStTy ℓ Pt).denote) (w0 : BitVec 256),
      HInv(capK, u) s → SatBV(capK) w0 → HInv(capK, u) (s.1, .inr (.inl w0)) := by
    rintro s w0 ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _⟩ hw
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hw⟩
  have hUnk : SOF (fun ρ : Env [.unit, hybSessStTy ℓ Pt] => P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inl (envHd ρ))
      (LRc (liftFsCoinComp (compilePureComp M0
        (Comp.bind (Γ := ([.unit, stTy] : List (HybSrcTy ℓ Pt))) (u := OutSrc) (Comp.sample (Sum.inr (.base true)) .unit)
          (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ .zero)))) (.inr (.inl (.var .zero))))))))))
      (fun ρ ws => SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl ρ)).1 ∧ HInv(capK, u) ws.2) Bs256 :=
    (SessOK.liftRe_bind (Qb := fun (ρ : Env [.unit, hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
        SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl ρ)).1 ∧ HInv(capK, u) ws.2)
      (hybSampBv256_true_real_sessOK (Γ := [.unit, stTy]) hKlo hS _)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
        rcases ρ with _ | ⟨w0, _ | ⟨_, _ | ⟨s, _⟩⟩⟩; exact ⟨hp.2, rfl, hSetSeed s w0 hp.1.1 hp.2⟩)).conseq
      (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  let PRest : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt] → Prop :=
    fun ρ => P0 (envTl ρ) ∧ (envHd (envTl ρ)).2 = .inr (envHd ρ)
  have hSeed : SOF (fun ρ : Env [BV256, Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt] =>
        PRest (envTl ρ) ∧ envHd (envTl ρ) = .inl (envHd ρ))
      (LRc (liftFsCoinComp (compilePureComp M0 (Comp.ret (Γ := [bt .ss, RestSrc, stTy]) (t := OutSrc)
        (.pair (.var .zero) (.var (.succ (.succ .zero))))))))
      (fun ρ ws => SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧ HInv(capK, u) ws.2) 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨w0, _ | ⟨sr, _ | ⟨s, _⟩⟩⟩
      have hsl : s.2 = .inr (.inl w0) := hp.1.2.trans (congrArg Sum.inr hp.2)
      have hs0 : HInv(capK, u) s := hp.1.1
      rcases hs0 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      have hinv := h12; rw [hsl] at hinv; exact ⟨hinv, rfl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  have hMat : SOF (fun ρ : Env [Ty.prod .nat (.prod BV256 BV256), Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt] =>
        PRest (envTl ρ) ∧ envHd (envTl ρ) = .inr (envHd ρ))
      (LRc (liftFsCoinComp (compilePureComp M0
        (Comp.bind (Γ := [MatElemSrc, RestSrc, stTy]) (u := OutSrc) (Comp.sample (Sum.inr (.base true)) .unit)
          (.ret (.pair (.var .zero) (.pair (.fst (.var (.succ (.succ (.succ .zero))))) (.inr (.inl (.var .zero))))))))))
      (fun ρ ws => SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧ HInv(capK, u) ws.2) Bs256 :=
    (SessOK.liftRe_bind (Qb := fun (ρ : Env [Ty.prod .nat (.prod BV256 BV256),
        Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
        SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧ HInv(capK, u) ws.2)
      (hybSampBv256_true_real_sessOK (Γ := [MatElemSrc, RestSrc, stTy]) hKlo hS _)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
        rcases ρ with _ | ⟨w0, _ | ⟨_, _ | ⟨_, _ | ⟨s, _⟩⟩⟩⟩; exact ⟨hp.2, rfl, hSetSeed s w0 hp.1.1.1 hp.2⟩)).conseq
      (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hRest := (SessOK.liftRe_caseSum_any (.var .zero : Expr FOps [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt] _)
    (Qe := fun (ρ : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt]) v => envHd ρ = v)
    (Q := fun (ρ : Env [Ty.sum BV256 (.prod .nat (.prod BV256 BV256)), hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
      SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl ρ)).1 ∧ HInv(capK, u) ws.2)
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ => by cases ρ with | cons _ _ => rfl)
    hSeed hMat).conseq (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (SessOK.liftRe_caseSum_any (.snd (.var .zero) : Expr FOps [hybSessStTy ℓ Pt] (HybSlotAtomTy ℓ Pt))
    (Qe := fun (ρ : Env [hybSessStTy ℓ Pt]) sl => (envHd ρ).2 = sl)
    (Q := fun (ρ : Env [hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
      SatBV(capK) ws.1 ∧ ws.2.1 = (envHd ρ).1 ∧ HInv(capK, u) ws.2)
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ => by cases ρ with | cons _ _ => rfl)
    hUnk hRest).conseq (B' := Bs256) (fun _ h => h) (fun _ _ _ h => h) (by omega)

@[expose] def chainFromBudget (capK qSim : ℕ) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  qSim * prgGenOpBudget (w := w) capK opW

theorem chainFromBody_real_sessOK_le {capK uMax qR j : ℕ}
    (hBK : FsMultiRouterBudget w capK uMax ℓ qR j) (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf) :
    ∃ Bch : ℕ, ShieldLe Bch (chainFromBudget (w := w) capK (2 * qR + 4) opW) ∧
      SOF (fun ρ : Env [.prod .nat (.prod BV256 .nat)] =>
          (envHd ρ).1 ≤ uMax ∧ SatBV(capK) (envHd ρ).2.1 ∧ (envHd ρ).2.2 ≤ uMax)
        (LRc (liftFsCoinComp (compilePureComp M0 (chainFromBody (Γ := []) Ae ChG 1 1 (2 * qR + 4)))))
        (fun _ wOut => SatBV(capK) wOut) Bch := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have h2uFit : 2 * uMax < 2 ^ w := by
    have : 2 * uMax + 2 ≤ (uMax + 1) * (maxForwardJumps + 1) :=
      (Nat.mul_le_mul_left (uMax + 1) (by decide : 2 ≤ maxForwardJumps + 1)).trans' (by omega)
    omega
  have h1w : Fits w 1 :=
    lt_of_le_of_lt (by decide : 1 ≤ 4) (lt_of_le_of_lt (Nat.le_add_left 4 (2 * qR)) hBK.fits_qSim)
  obtain ⟨Bprg, hBprg_le, hPrg⟩ := prgGenOp_sessOK_le (idOf := idOf) hBK opW hHK
  let IterCtx : List (HybSrcTy ℓ Pt) := [Ty.prod .nat (bt .ss), .prod .nat (.prod (bt .ss) .nat)]
  let P0 : Env [.prod .nat (.prod BV256 .nat)] → Prop := fun ρ =>
    (envHd ρ).1 ≤ uMax ∧ SatBV(capK) (envHd ρ).2.1 ∧ (envHd ρ).2.2 ≤ uMax
  let initE : Expr FOps [.prod .nat (.prod BV256 .nat)] (.prod .nat BV256) := .pair (.nat 0) (.fst (.snd (.var .zero)))
  have hInit : SOF P0 (LRe initE) (fun _ stp => SatBV(capK) stp.2) 0 :=
    SessOK.liftRe_ret (B := 0) initE (liftQFree_of_noOpsB _ rfl) (fun _ _ _ => ⟨Nat.two_pow_pos w, trivial⟩)
      (fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.2.1) (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ)
  have hIterBody : ∀ _ < 2 * qR + 4,
      SOF (fun ρ : Env [.prod .nat BV256, .prod .nat (.prod BV256 .nat)] => P0 (envTl ρ) ∧ SatBV(capK) (envHd ρ).2)
        (LRc (liftFsCoinComp (compilePureComp M0 (Comp.ret (Γ := IterCtx) (t := .prod .nat (bt .ss))
          (.ite (.lt (.fst (.var .zero)) (.snd (.snd (.var (.succ .zero)))))
            (.pair (.add (.fst (.var .zero)) (.nat 1))
              (.fst (prgGenE Ae ChG 1 1 (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero))) (.snd (.var .zero))))))
            (.var .zero))))))
        (fun _ stp' => SatBV(capK) stp'.2) Bprg := fun _ _ => by
    have hPrgCall : SOF (fun ρ : Env [.prod .nat BV256, .prod .nat (.prod BV256 .nat)] =>
          (P0 (envTl ρ) ∧ SatBV(capK) (envHd ρ).2) ∧ (envHd ρ).1 < (envHd (envTl ρ)).2.2)
        (LRe (liftFsExpr (compilePureExpr M0 (prgGenE (Γ := IterCtx) Ae ChG 1 1
          (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero))) (.snd (.var .zero)))))))
        (fun _ p => SatBV(capK) p.1) Bprg :=
      SessOK.liftPureOp M0 (Γ := IterCtx) (.inl ())
        (.pair (.add (.fst (.var (.succ .zero))) (.fst (.var .zero))) (.snd (.var .zero))) hPrg
        (SessOK.liftRe_ret (B := 0) _ (liftQFree_of_noOpsB _ rfl)
          (fun ρ hp _ => by
            rcases ρ with _ | ⟨⟨k0, _⟩, _ | ⟨⟨c0, _, m0⟩, _⟩⟩
            have hc0 : c0 ≤ uMax := hp.1.1.1; have hm0 : m0 ≤ uMax := hp.1.1.2.2; have hk0 : k0 < m0 := hp.2
            have hck : c0 + k0 < 2 * uMax := by rw [Nat.two_mul]; exact Nat.add_lt_add_of_le_of_lt hc0 (lt_of_lt_of_le hk0 hm0)
            exact ⟨⟨trivial, trivial, hck.trans h2uFit⟩, trivial⟩)
          (fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.1.2)
          (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ))
        (fun _ _ _ _ _ hy => hy.1) (Nat.zero_add Bprg).le
    have hThenE := (SessOK.liftReE_pair _ _
      (SessOK.liftRe_ret (Q := fun _ _ => True) (B := 0) (.add (.fst (.var .zero)) (.nat 1))
        (liftQFree_of_noOpsB _ rfl)
        (fun ρ hp _ => by
          rcases ρ with _ | ⟨⟨k0, _⟩, _ | ⟨⟨_, _, m0⟩, _⟩⟩
          have hm0 : m0 ≤ uMax := hp.1.1.2.2; have hk0 : k0 < m0 := hp.2
          have hk1 : k0 + 1 ≤ 2 * uMax := (Nat.succ_le_of_lt (lt_of_lt_of_le hk0 hm0)).trans (Nat.le_mul_of_pos_left uMax Nat.zero_lt_two)
          exact ⟨trivial, h1w, lt_of_le_of_lt hk1 h2uFit⟩)
        (fun _ _ _ => trivial) (fun ρ _ _ => exprWork_zero_of_noOpsB _ rfl ρ))
      (SessOK.liftReE_fst _ hPrgCall)).conseq (B' := Bprg) (fun _ h => h) (fun _ _ _ h => h.2) (by omega)
    exact (SessOK.liftReE_ite_notQFree
      (Qc := fun (ρ : Env [.prod .nat BV256, .prod .nat (.prod BV256 .nat)]) b => b = true → (envHd ρ).1 < (envHd (envTl ρ)).2.2)
      _ _ _ rfl (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ hb => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact of_decide_eq_true hb)
      (hThenE.conseq (fun _ hp => ⟨hp.1, hp.2 rfl⟩) (fun _ _ _ h => h) le_rfl)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.1.2)).conseq
      (B' := Bprg) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  have hIter := (SessOK.liftRe_iter_any (n := 2 * qR + 4) initE (fun _ _ stp => SatBV(capK) stp.2)
    hBK.fits_qSim hInit hIterBody).conseq (B' := (2 * qR + 4) * Bprg) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact ⟨(2 * qR + 4) * Bprg, ⟨Nat.mul_le_mul_left _ hBprg_le.out⟩,
    (SessOK.liftRe_bind (Qb := fun _ wOut => SatBV(capK) wOut) hIter
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by cases ρ with | cons _ _ => exact hp.2)).conseq
      (B' := (2 * qR + 4) * Bprg) (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

@[expose] def senderKeyBudget (capK qSim Bs256 : ℕ)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ) : ℕ :=
  Bs256 + chainFromBudget (w := w) capK qSim opW

theorem senderKeyBody_real_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bsk : ℕ, ShieldLe Bsk (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SOF (fun ρ : Env [hybSessStTy ℓ Pt] => HInv(capK, u) (envHd ρ))
        (LRc (liftFsCoinComp (compilePureComp M0 (senderKeyBody (Γ := []) Ae ChG 1 1 (2 * qR + 4)))))
        (fun ρ ws => SatBV(capK) ws.1 ∧ ws.2.1 = (envHd ρ).1 ∧ HInv(capK, u) ws.2) Bsk := by
  have hKlo := hBK.2.1
  obtain ⟨Bch, hBch_le, hChain0⟩ := chainFromBody_real_sessOK_le (idOf := idOf) hBK opW hHK
  have hRev0 := revealBody_real_sessOK_le (K := K) (Dh := Dh) (encPt := encPt) (decT := decT)
    (lam := lam) (hw0 := hw0) (idOf := idOf) (u := u) hKlo hS
  let I_hyb := Iface.withSamp
    (CryptoGames.PRG.Costed.prgIface (fsSig (BitVec 256) (BitVec 256) (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt))
    (CryptoGames.OTCCA.Costed.idealSamplers (.prod .nat (bt .ad)) (bt .ct) (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
  let P0 : Env [hybSessStTy ℓ Pt] → Prop := fun ρ => HInv(capK, u) (envHd ρ)
  let PC : Env [.nat, hybSessStTy ℓ Pt] → Prop := fun ρ => P0 (envTl ρ) ∧ (envHd (envTl ρ)).1.1.1.2.1 = some (envHd ρ)
  have hRevCall : SOF (fun ρ : Env [.nat, hybSessStTy ℓ Pt] => PC ρ ∧ (envHd (envTl ρ)).1.2.2.2.1 = none)
      (LRc (liftFsCoinComp (compilePureComp M0 (callC (Γ := ([.nat, stTy] : List (HybSrcTy ℓ Pt)))
        (.var (.succ .zero)) (revealBody (I₀ := I_hyb) Ae ChG 1 1)))))
      (fun ρ ws => SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl ρ)).1 ∧ HInv(capK, u) ws.2) Bs256 :=
    SessOK.liftCallC_real M0 (Γ := ([.nat, stTy] : List (HybSrcTy ℓ Pt))) (.var (.succ .zero))
      (revealBody (I₀ := I_hyb) Ae ChG 1 1) (revealBody (I₀ := I_hyb) (Γ := []) Ae ChG 1 1) rfl
      (Pm := fun s => HInv(capK, u) s)
      (Qm := fun s ws => SatBV(capK) ws.1 ∧ ws.2.1 = s.1 ∧ HInv(capK, u) ws.2) hRev0
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) (Q := fun ρ s => s = envHd (envTl ρ))
        fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
      (fun ρ s hp hs => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; subst hs; exact hp.1.1)
      (fun ρ s _ _ hs hq => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; subst hs; exact hq) (Nat.zero_add Bs256).le
  have hSomeW : SOF (fun ρ : Env [BV256, .nat, hybSessStTy ℓ Pt] =>
        PC (envTl ρ) ∧ (envHd (envTl (envTl ρ))).1.2.2.2.1 = some (envHd ρ))
      (LRc (liftFsCoinComp (compilePureComp M0 (Comp.bind
        (Γ := ([bt .ss, .nat, stTy] : List (HybSrcTy ℓ Pt))) (u := (Ty.prod (bt .ss) stTy : HybSrcTy ℓ Pt))
        (chainFromC Ae ChG 1 1 (2 * qR + 4) (.var (.succ .zero)) (.var .zero)
          (.sub (hsLastSent (.fst (.var (.succ (.succ .zero))))) (.var (.succ .zero))))
        (.ret (.pair (.var .zero) (.var (.succ (.succ (.succ .zero))))))))))
      (fun ρ ws => SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧ HInv(capK, u) ws.2) Bch := by
    have hChCall : SOF (fun ρ : Env [BV256, .nat, hybSessStTy ℓ Pt] =>
          PC (envTl ρ) ∧ (envHd (envTl (envTl ρ))).1.2.2.2.1 = some (envHd ρ))
        (LRc (liftFsCoinComp (compilePureComp M0
          (chainFromC (Γ := ([bt .ss, .nat, stTy] : List (HybSrcTy ℓ Pt))) Ae ChG 1 1 (2 * qR + 4)
            (.var (.succ .zero)) (.var .zero)
            (.sub (hsLastSent (.fst (.var (.succ (.succ .zero))))) (.var (.succ .zero)))))))
        (fun _ w' => SatBV(capK) w') Bch :=
      SessOK.liftCallC_real M0 (Γ := ([bt .ss, .nat, stTy] : List (HybSrcTy ℓ Pt))) _
        (chainFromBody Ae ChG 1 1 (2 * qR + 4)) (chainFromBody (Γ := []) Ae ChG 1 1 (2 * qR + 4)) rfl
        (Pm := fun x : (Ty.prod .nat (.prod BV256 .nat)).denote => x.1 ≤ uMax ∧ SatBV(capK) x.2.1 ∧ x.2.2 ≤ uMax)
        (Qm := fun _ w' => SatBV(capK) w') hChain0
        (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w)
          (Q := fun _ (x : (Ty.prod .nat (.prod BV256 .nat)).denote) => x.1 ≤ uMax ∧ SatBV(capK) x.2.1 ∧ x.2.2 ≤ uMax)
          fun ρ hp _ => by
            rcases ρ with _ | ⟨w0, _ | ⟨c, _ | ⟨s, _⟩⟩⟩
            rcases hp.1.1 with ⟨hls, hca, _, _, _, _, _, _, _, _, hck, _⟩
            exact ⟨(hca c hp.1.2).trans hu, hck w0 hp.2, (Nat.sub_le _ _).trans (hls.trans hu)⟩)
        (fun _ _ _ h => h) (fun _ _ _ _ _ hq => hq) (Nat.zero_add Bch).le
    exact (SessOK.liftRe_bind (Qb := fun (ρ : Env [BV256, .nat, hybSessStTy ℓ Pt])
          (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
          SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl (envTl ρ))).1 ∧ HInv(capK, u) ws.2) hChCall
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by
        rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨hp.2, rfl, hp.1.1.1⟩)).conseq
      (B' := Bch) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bch).le
  have hInner := (SessOK.liftRe_caseOpt_any (liftFsExpr (compilePureExpr M0
      (hsCorrKey (Γ := ([.nat, stTy] : List (HybSrcTy ℓ Pt))) (.fst (.var (.succ .zero))))))
    (Qe := fun (ρ : Env [.nat, hybSessStTy ℓ Pt]) ck => (envHd (envTl ρ)).1.2.2.2.1 = ck)
    (Q := fun (ρ : Env [.nat, hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
      SatBV(capK) ws.1 ∧ ws.2.1 = (envHd (envTl ρ)).1 ∧ HInv(capK, u) ws.2)
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
    hRevCall hSomeW).conseq (B' := Bs256 + Bch) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact ⟨Bs256 + Bch, ⟨Nat.add_le_add le_rfl hBch_le.out⟩,
    (SessOK.liftRe_caseOpt_any (liftFsExpr (compilePureExpr M0
        (hsCorrAt (Γ := ([stTy] : List (HybSrcTy ℓ Pt))) (.fst (.var .zero)))))
      (Qe := fun (ρ : Env [hybSessStTy ℓ Pt]) ca => (envHd ρ).1.1.1.2.1 = ca)
      (Q := fun (ρ : Env [hybSessStTy ℓ Pt]) (ws : (Ty.prod BV256 (hybSessStTy ℓ Pt)).denote) =>
        SatBV(capK) ws.1 ∧ ws.2.1 = (envHd ρ).1 ∧ HInv(capK, u) ws.2)
      (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ _ _ => by cases ρ with | cons _ _ => rfl)
      (hRev0.conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl) hInner).conseq
      (B' := Bs256 + Bch) (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

private theorem eval_caseOpt_id {S : Sig} {O : Ops S} {Γ : List (Ty S)} {a : Ty S}
    (e : Expr O Γ (.opt a)) (en : Expr O Γ a) (ρ : Env Γ) :
    (Expr.caseOpt e en (.var .zero)).eval ρ = (e.eval ρ).getD (en.eval ρ) := by
  dsimp only [Expr.eval]; cases e.eval ρ <;> rfl

theorem corruptSenderBody_real_sessOK_le {capK u uMax qR j Bbool Bs128 Bs256 : ℕ}
    (hu : u ≤ uMax) (la : Bool) (hBK : FsMultiRouterBudget w capK uMax ℓ qR j)
    (opW : (o : (FOps).Op) → Shp ((FOps).dom o) → ℕ)
    (hHK : (RH(capK, opW)).Sound I0 hw0 (aEnc ℓ Pt) Af Wdf)
    (hS : BaseSampBounds Af Wdf Bbool Bs128 Bs256) :
    ∃ Bcs : ℕ, ShieldLe Bcs (senderKeyBudget (w := w) capK (2 * qR + 4) Bs256 opW) ∧
      SOF (fun ρ : Env [hybSessStTy ℓ Pt] => HInv(capK, u) (envHd ρ))
        (LRc (liftFsCoinComp (compilePureComp M0 (corruptSenderBody (Γ := []) Ae ChG 1 1 (2 * qR + 4) la))))
        (fun _ rs => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧
          HInv(capK, u) rs.2) Bcs := by
  have hNatFit : (uMax + 1) * (maxForwardJumps + 1) + 2 * qR + 8 < 2 ^ w := hBK.fits_nat
  have huMaxNat : u ≤ maxWNat w := le_maxWNat_of_fits <| by
    have := (Nat.add_le_add_right hu 1).trans (Nat.le_mul_of_pos_right (uMax + 1) (show 0 < maxForwardJumps + 1 by omega))
    show u < 2 ^ w; omega
  obtain ⟨Bsk, hBsk_le, hSk⟩ := senderKeyBody_real_sessOK_le (idOf := idOf) (u := u) hu hBK opW hHK hS
  let OutSrc : HybSrcTy ℓ Pt := Ty.prod (.opt rssTy) stTy
  let P0 : Env [hybSessStTy ℓ Pt] → Prop := fun ρ => HInv(capK, u) (envHd ρ)
  let Qout : Env [hybSessStTy ℓ Pt] → (Ty.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)).denote → Prop :=
    fun _ rs => Sat (aEnc ℓ Pt) (.opt fsSendStT) ((capK + 2, capK), maxWNat w) rs.1 ∧ HInv(capK, u) rs.2
  have hEndedArm : SOF (fun ρ => P0 ρ ∧ True) (LRc (liftFsCoinComp (compilePureComp M0
      (Comp.ret (Γ := [stTy]) (t := OutSrc) (.pair .none (.var .zero)))))) Qout 0 :=
    SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun ρ hp _ => by cases ρ with | cons _ _ => exact ⟨trivial, hp.1⟩
  let mkHsAtom : ∀ {Δ : List (Ty (atomicSig ℓ Pt))}, Expr FOps Δ (HybHsAtomTy ℓ Pt) →
      Expr FOps Δ (.opt .nat) → Expr FOps Δ .bool → Expr FOps Δ (.opt BV256) → Expr FOps Δ (HybHsAtomTy ℓ Pt) :=
    fun st ca en ck =>
      .pair (.pair (.pair (.pair (.fst (.fst (.fst (.fst st)))) (.snd (.fst (.fst (.fst st)))))
        (.pair ca (.snd (.snd (.fst (.fst st))))))
        (.pair en (.pair (.fst (.snd (.snd (.fst st)))) (.snd (.snd (.snd (.fst st)))))))
        (.pair (.pair (.fst (.fst (.snd st))) (.snd (.fst (.snd st))))
          (.pair (.pair (.fst (.fst (.snd (.snd st)))) (.snd (.fst (.snd (.snd st)))))
            (.pair ck (.snd (.snd (.snd (.snd st)))))))
  let st0A : Expr FOps [hybSessStTy ℓ Pt] (HybHsAtomTy ℓ Pt) := .fst (.var .zero)
  let laTrueAtomE : Expr FOps [hybSessStTy ℓ Pt] (.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)) :=
    .pair .none (.pair (mkHsAtom st0A (.fst (.snd (.fst (.fst st0A)))) (.bool true) (.fst (.snd (.snd (.snd st0A))))) (.snd (.var .zero)))
  have hLaTrue : SOF (fun ρ => (P0 ρ ∧ True) ∧ True) (LRc (.ret laTrueAtomE)) Qout 0 :=
    SessOK.liftRe_ret_pure laTrueAtomE rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨s, _ | _⟩
      rcases hp.1.1 with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      exact ⟨trivial, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  let st0B : Expr FOps [.prod BV256 (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt] (HybHsAtomTy ℓ Pt) := .fst (.var (.succ .zero))
  let st1B : Expr FOps [.prod BV256 (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt] (HybHsAtomTy ℓ Pt) := .fst (.snd (.var .zero))
  let csRetAtomE : Expr FOps [.prod BV256 (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt] (.prod (.opt fsSendStT) (hybSessStTy ℓ Pt)) :=
    .pair (.some (.pair (.fst (.var .zero)) (.snd (.fst (.fst (.fst st0B))))))
      (.pair (mkHsAtom st1B (.some (.caseOpt (.fst (.snd (.fst (.fst st0B)))) (.snd (.fst (.fst (.fst st0B)))) (.var .zero)))
        (.fst (.snd (.fst st1B))) (.some (.caseOpt (.fst (.snd (.snd (.snd st0B)))) (.fst (.var .zero)) (.var .zero))))
        (.snd (.snd (.var .zero))))
  have hCsRet : SOF (fun ρ : Env [.prod BV256 (hybSessStTy ℓ Pt), hybSessStTy ℓ Pt] =>
        ((P0 (envTl ρ) ∧ True) ∧ True) ∧
        (SatBV(capK) (envHd ρ).1 ∧ (envHd ρ).2.1 = (envHd (envTl ρ)).1 ∧ HInv(capK, u) (envHd ρ).2))
      (LRc (.ret csRetAtomE)) (fun ρ rs => Qout (envTl ρ) rs) 0 :=
    SessOK.liftRe_ret_pure csRetAtomE rfl (Nat.two_pow_pos w) fun ρ hp _ => by
      rcases ρ with _ | ⟨ws, _ | ⟨s, _ | _⟩⟩
      rcases hp.1.1.1 with ⟨h0_1, h0_2, _, _, _, _, _, _, _, _, h0_11, _⟩
      rcases hp.2.2.2 with ⟨h1_1, _, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, _, h1_12⟩
      refine ⟨⟨hp.2.1, h0_1.trans huMaxNat⟩, h1_1, ?_, h1_3, h1_4, h1_5, h1_6, h1_7, h1_8, h1_9, h1_10, ?_, h1_12⟩
      · intro c' hc'; change Option.some _ = some c' at hc'; cases hc'; rw [eval_caseOpt_id]
        change s.1.1.1.2.1.getD s.1.1.1.1.2 ≤ u
        cases hca : s.1.1.1.2.1 with | none => exact h0_1 | some c0 => exact h0_2 c0 hca
      · intro ck' hck'; change Option.some _ = some ck' at hck'; cases hck'; rw [eval_caseOpt_id]
        change SatBV(capK) (s.1.2.2.2.1.getD ws.1)
        cases hck : s.1.2.2.2.1 with | none => exact hp.2.1 | some ck0 => exact h0_11 ck0 hck
  have hLaFalse := (SessOK.liftRe_bind (Qb := Qout)
    (hSk.conseq (P' := fun ρ => (P0 ρ ∧ True) ∧ True) (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
    hCsRet).conseq (B' := Bsk) (fun _ h => h) (fun _ _ _ h => h) (Nat.add_zero Bsk).le
  have hElse := (SessOK.liftRe_ite_any (.bool la) (Qb := fun _ _ => True)
    (SessOK.liftRe_ret_pure (.bool la) rfl (Nat.two_pow_pos w) fun _ _ _ => trivial)
    hLaTrue hLaFalse).conseq (B' := Bsk) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact ⟨Bsk, hBsk_le, (SessOK.liftRe_ite_any (liftFsExpr (compilePureExpr M0
      (hsEnded (Γ := ([stTy] : List (HybSrcTy ℓ Pt))) (.fst (.var .zero))))) (Qb := fun _ _ => True)
    (SessOK.liftRe_ret_pure _ rfl (Nat.two_pow_pos w) fun _ _ _ => trivial) hEndedArm hElse).conseq
    (B' := Bsk) (fun _ h => h) (fun _ _ _ h => h) (by omega)⟩

end HybMonadicSubroutines

end Computational.Proofs.WordRAM.Session.RouterQuerySessOKGen
