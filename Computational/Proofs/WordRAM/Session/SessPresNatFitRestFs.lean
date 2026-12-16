/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.FsAtomicBundles  -- proof-setup: allow-public-import fsCostedRedsInst appears in public theorem signatures
public import Computational.Proofs.WordRAM.Compile.CompileSim  -- proof-setup: allow-public-import AllGameQueries appears in public theorem signatures
public import Computational.Proofs.WordRAM.Session.ClassesInst  -- proof-setup: allow-public-import natFieldsFit/dslMaps/v1SessionRedsHaltedClamped appear in public theorem signatures
import Computational.Proofs.LibsignalCli.HeadlineSession
import Computational.Proofs.ReductionDsl.FSAEAD.HybridCosted
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs

/-!
# `.nat`-leaf width preservation (`natFieldsFit`) for FS `multiRed` and `multiRedAuth`
**Not trusted.** Characterizes every `SlotG` query emitted by `multiRed` / `multiRedAuth` via
`SlotFromPub`, discharging `.nat`-leaf width preservation and providing the shared hook for
`SessPresQueryFit`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CBC (Plain)
open CryptoGames.CKA (DHFun)
open CryptoGames.FSAEAD.Thm5.Costed (callC challengeBody decIdxBody deliverBody encIdxBody
  hybHandlePreC injectBody otSpecialDecC otSpecialEncC receiveBody stTy transmitBody)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.Ratchet.LibsignalInst (LibsignalMsgPublicPart lAeadR lChainPRG lIdeal)
open CryptoGames.SM.Construction (Header)
open CryptoVerification.E2E (FsPubAdv SlotAdv idsOf v1SessionRedsHaltedClamped
  v1SessionRedsHaltedClamped_fs)
open CryptoVerification.E2E.RAM (FsPubG SlotG fsQ sessionRAMTimeMax)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSession (LCt evalTwoStage1)
open CryptoVerification.LibsignalSpqrV1 (Bytes MlKem)
open MainSecurity (RAMWidthOK)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty UniformSamplerTag fig8PubAdOfV fig8PubAdV
  fsaeadRatchetCodec lctV slotAdV slotOtccaCodec slotOtccaTargetIface wireSaltCtOfV wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicBundles (fsCostedRedsInst fsMultiRedAtomic
  fsMultiRedAuthAtomic hybBaseTy multiMacroBundle)
open Computational.Proofs.ReductionDsl.FsAtomicMacros (PureMacroBundle compWkTop1_eval
  compilePureComp compilePureExpr fig8PubAdOfV_fig8PubAdV mapPureCtx mapPureVar
  wireSaltCtOfV_wireSaltCtV)
open Computational.Proofs.ReductionDsl.FsAtomicOps (clampedProtoSignalCodec)
open Computational.Proofs.ReductionDsl.MacroLift (guardTwoStageRed mapTy)
open Computational.Proofs.WordRAM.Compile.CompileSim (AllGameQueries)
open Computational.Proofs.WordRAM.Session.DslMaps (dslMaps fsDslMaps)
open Computational.Proofs.WordRAM.Session.NatFieldsFit (Ty.NatLeavesFit natFieldsFit)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (allGameQueries_bind
  allGameQueries_comp_of_queries_zero allGameQueries_evalTwoStage1_of_handlePre
  allGameQueries_map_query_inr allGameQueries_mono allGameQueries_of_noQueryB
  fsSlotBound_lt_two_pow_of_ramWidthOK noQueryB queries_compilePureComp_eq_zero
  queries_zero_of_noQueryB sampleIdealComp_queries_zero)

namespace Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs

section Helpers
private def cpcEnv {S₀ S : Sig} (baseTy : S₀.Base → Ty S) (Γ : List (Ty S₀)) : Type :=
  Env (mapPureCtx baseTy Γ)
private def envNil {S₀ S : Sig} (baseTy : S₀.Base → Ty S) : cpcEnv baseTy [] := .nil
private def envCons {S₀ S : Sig} (baseTy : S₀.Base → Ty S) {u : Ty S₀} {Γ : List (Ty S₀)}
    (x : (mapTy baseTy u).denote) (ρ : cpcEnv baseTy Γ) : cpcEnv baseTy (u :: Γ) := .cons x ρ
private def cpcEval {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type}
    {G : OracleSpec.{0, 0} κ} {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (c : Comp O₀ I₀ Γ t) (ρ : cpcEnv M.baseTy Γ) :
    OracleComp (unifSpec + G) (mapTy M.baseTy t).denote := (compilePureComp M c).eval ρ
private def cpeEval {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {ι : Type}
    {T : OracleSpec.{0, 0} ι} {I₀ : Iface S₀ T} {I : Iface S T}
    (M : PureMacroBundle O₀ O I₀ I) {Γ : List (Ty S₀)} {t : Ty S₀}
    (e : Expr O₀ Γ t) (ρ : cpcEnv M.baseTy Γ) : (mapTy M.baseTy t).denote :=
  (compilePureExpr M e).eval ρ
section CpcRules
variable {S₀ S : Sig} {O₀ : Ops S₀} {O : Ops S} {κ : Type} {G : OracleSpec.{0, 0} κ}
  {I₀ : Iface S₀ (unifSpec + G)} {I : Iface S (unifSpec + G)} (M : PureMacroBundle O₀ O I₀ I)
private theorem allGameQueries_cpcEval_env2 {u v t : Ty S₀} {P : G.Domain → Prop}
    {c : Comp O₀ I₀ [u, v] t} {x : (mapTy M.baseTy u).denote} {y : (mapTy M.baseTy v).denote}
    (h : AllGameQueries P (cpcEval M c (envCons M.baseTy x (envCons M.baseTy y (envNil M.baseTy))))) :
    AllGameQueries P ((compilePureComp M c).eval (.cons x (.cons y .nil))) := h
attribute [local irreducible] cpcEnv envNil envCons cpcEval cpeEval
private theorem cpc_ret {Γ : List (Ty S₀)} {t : Ty S₀} {P : G.Domain → Prop}
    {e : Expr O₀ Γ t} {ρ : cpcEnv M.baseTy Γ} : AllGameQueries P (cpcEval M (.ret e) ρ) := by
  unfold cpcEval cpcEnv at *; trivial
private theorem cpc_bind {Γ : List (Ty S₀)} {u t : Ty S₀} {P : G.Domain → Prop}
    {c : Comp O₀ I₀ Γ u} {k : Comp O₀ I₀ (u :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    (hc : AllGameQueries P (cpcEval M c ρ))
    (hk : ∀ x, AllGameQueries P (cpcEval M k (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.bind c k) ρ) := by
  unfold cpcEval envCons cpcEnv at *; exact allGameQueries_bind hc hk
private theorem cpc_callC {Γ : List (Ty S₀)} {u t : Ty S₀} {P : G.Domain → Prop}
    {e : Expr O₀ Γ u} {k : Comp O₀ I₀ (u :: Γ) t} {ρ : cpcEnv M.baseTy Γ}
    (hk : ∀ x, x = cpeEval M e ρ → AllGameQueries P (cpcEval M k (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.bind (.ret e) k) ρ) := by
  have hk' := hk (cpeEval M e ρ) rfl
  unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind]; exact hk'
private theorem cpc_ite {Γ : List (Ty S₀)} {t : Ty S₀} {P : G.Domain → Prop}
    {b : Expr O₀ Γ .bool} {c d : Comp O₀ I₀ Γ t} {ρ : cpcEnv M.baseTy Γ}
    (hc : cpeEval M b ρ = true → AllGameQueries P (cpcEval M c ρ))
    (hd : cpeEval M b ρ = false → AllGameQueries P (cpcEval M d ρ)) :
    AllGameQueries P (cpcEval M (.ite b c d) ρ) := by
  cases h : cpeEval M b ρ <;>
    (have h' := (by first | exact hd h | exact hc h)
     unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h')
private theorem cpc_caseOpt {Γ : List (Ty S₀)} {u t : Ty S₀} {P : G.Domain → Prop}
    {e : Expr O₀ Γ (.opt u)} {n : Comp O₀ I₀ Γ t} {s : Comp O₀ I₀ (u :: Γ) t}
    {ρ : cpcEnv M.baseTy Γ}
    (hn : cpeEval M e ρ = none → AllGameQueries P (cpcEval M n ρ))
    (hs : ∀ x, cpeEval M e ρ = some x → AllGameQueries P (cpcEval M s (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.caseOpt e n s) ρ) := by
  cases h : cpeEval M e ρ with
  | none =>
    have h' := hn h; unfold cpcEval cpeEval cpcEnv at *
    dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'
  | some x =>
    have h' := hs x h; unfold cpcEval cpeEval envCons cpcEnv at *
    dsimp only [compilePureComp, Comp.eval]; rw [h]; exact h'
private theorem cpc_caseSum_inl {Γ : List (Ty S₀)} {u v t : Ty S₀} {P : G.Domain → Prop}
    {e : Expr O₀ Γ (.sum u v)} {l : Comp O₀ I₀ (u :: Γ) t} {r : Comp O₀ I₀ (v :: Γ) t}
    {ρ : cpcEnv M.baseTy Γ} {x : (mapTy M.baseTy u).denote} (he : cpeEval M e ρ = Sum.inl x)
    (hl : AllGameQueries P (cpcEval M l (envCons M.baseTy x ρ))) :
    AllGameQueries P (cpcEval M (.caseSum e l r) ρ) := by
  unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [he]; exact hl
private theorem cpc_caseSum_inr {Γ : List (Ty S₀)} {u v t : Ty S₀} {P : G.Domain → Prop}
    {e : Expr O₀ Γ (.sum u v)} {l : Comp O₀ I₀ (u :: Γ) t} {r : Comp O₀ I₀ (v :: Γ) t}
    {ρ : cpcEnv M.baseTy Γ} {y : (mapTy M.baseTy v).denote} (he : cpeEval M e ρ = Sum.inr y)
    (hr : AllGameQueries P (cpcEval M r (envCons M.baseTy y ρ))) :
    AllGameQueries P (cpcEval M (.caseSum e l r) ρ) := by
  unfold cpcEval cpeEval envCons cpcEnv at *; dsimp only [compilePureComp, Comp.eval]; rw [he]; exact hr
private theorem cpc_query {Γ : List (Ty S₀)} {P : G.Domain → Prop}
    {g : I₀.Tag} {e : Expr O₀ Γ (I₀.dom g)} {ρ : cpcEnv M.baseTy Γ}
    (hq : ∀ qv, qv = cpeEval M e ρ → AllGameQueries P ((M.queryMacro g).eval (.cons qv .nil))) :
    AllGameQueries P (cpcEval M (.query g e) ρ) := by
  have hq' := hq (cpeEval M e ρ) rfl
  unfold cpcEval cpeEval cpcEnv at *; dsimp only [compilePureComp, Comp.eval]
  rw [pure_bind, compWkTop1_eval]; exact hq'
private theorem cpc_qzero (hfwd : ∀ n, I.fwdU n = query (spec := unifSpec + G) (.inl n))
    (hsmp : ∀ s, (M.sampMacro s).queries (fun _ => 1) (fun _ => 0) = 0)
    {P : G.Domain → Prop} {Γ : List (Ty S₀)} {t : Ty S₀}
    {c : Comp O₀ I₀ Γ t} {ρ : cpcEnv M.baseTy Γ} (hq : noQueryB c = true := by rfl) :
    AllGameQueries P (cpcEval M c ρ) := by
  unfold cpcEval cpcEnv at *
  exact allGameQueries_comp_of_queries_zero hfwd P _
    (queries_compilePureComp_eq_zero M hsmp c (queries_zero_of_noQueryB c hq)) ρ
end CpcRules
end Helpers
section MultiRed
attribute [local irreducible] cpcEnv envNil envCons cpcEval cpeEval
variable {Pt : Type} [DecidableEq Pt] {ℓ w : ℕ}
private theorem multiMacroBundle_samp_queries_zero (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (s) :
    (((multiMacroBundle (Pt := Pt) C ℓ encT idOf).sampMacro s).queries
      (fun _ => 1) (fun _ => 0)) = 0 := by
  rcases s with ⟨⟩ | (_ | _ | (_ | _))
  · exact sampleIdealComp_queries_zero C encT
      (fun b => Comp.sample (I := slotOtccaTargetIface ℓ Pt) (UniformSamplerTag.base b) .unit)
      (fun _ => rfl)
  all_goals rfl
private abbrev HybSig (Pt : Type) (ℓ : ℕ) : Sig :=
  CryptoGames.FSAEAD.Costed.fsSig (BitVec 256) (BitVec 256)
    (Header Pt × LibsignalMsgPublicPart) Unit (Plain ℓ) LCt
private abbrev HybOps (Pt : Type) [DecidableEq Pt] (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) : Ops (HybSig Pt ℓ) :=
  Ops.sum
    (CryptoGames.PRG.Costed.prgOps (S := HybSig Pt ℓ)
      (.prod .nat (.base .ss)) (.prod (.base .ss) (.base .rs))
      (fun pw => (lChainPRG C.F pw.1).gen pw.2) 1)
    (CryptoGames.OTCCA.Costed.otccaOps (S := HybSig Pt ℓ)
      (.base .rs) (.prod .nat (.base .ad)) (.base .ad) (.base .msg) (.base .ct)
      (lAeadR C clampedProtoSignalCodec ℓ encT idOf) 1 .unit (fun _ => ()))
private abbrev HybMultiIface (Pt : Type) (C : Crypto) (ℓ : ℕ) (encT : Pt → PublicKey) :=
  Iface.withSamp
    (CryptoGames.OTCCA.Costed.otccaIface (S := HybSig Pt ℓ)
      (.prod .nat (.base .ad)) (.base .msg) (.base .ct)
      (lIdeal C clampedProtoSignalCodec ℓ encT) 1)
    (ReductionDsl.unifSamplers CryptoGames.FSAEAD.Costed.fsStateSampleSort (fun _ => 1))
private abbrev sampleIdealMulti (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
    {Δ : List (Ty (HybSig Pt ℓ))} (ia : Expr (HybOps Pt C ℓ encT idOf) Δ (.prod .nat (.base .ad))) :=
  Comp.sample (O := HybOps Pt C ℓ encT idOf) (I := HybMultiIface Pt C ℓ encT)
    (Sum.inl () : Unit ⊕ UniformSamplerTag Bool) ia

/-- Exact structural characterization of every `SlotG Pt ℓ` query emitted by `multiRed` or
`multiRedAuth` at `(qR, la)` when all input `FsPubG Pt ℓ` queries satisfy `P_in`. -/
@[expose] def SlotFromPub {Pt : Type} {ℓ : ℕ} (P_in : (FsPubG Pt ℓ).Domain → Prop)
    (qR : ℕ) (la : Bool) : (SlotG Pt ℓ).Domain → Prop
  | .inl ((i, a), msg) =>
      i < (if la then qR + (maxForwardJumps + 1) else qR) + 1 ∧
      (P_in (.inl (.inl (.inl (.inl (.inl (a, msg)))))) ∨
       ∃ m0 m1, (msg = m0 ∨ msg = m1) ∧
         P_in (.inl (.inl (.inl (.inl (.inr (a, m0, m1)))))))
  | .inr ((i, a), ct) =>
      i < (if la then qR + (maxForwardJumps + 1) else qR) + 1 ∧
      (P_in (.inl (.inr (a, (i, ct)))) ∨ P_in (.inr (a, (i, ct))))
section Bodies
variable (C : Crypto) (encT : Pt → PublicKey) (idOf : Party → IdentityKey)
local notation "MMB" => multiMacroBundle (Pt := Pt) C ℓ encT idOf
local notation "LAead" => lAeadR C clampedProtoSignalCodec ℓ encT idOf
local notation "LIdeal" => lIdeal C clampedProtoSignalCodec ℓ encT
local notation "HsT" => CryptoGames.FSAEAD.Thm5.Costed.hsTy (CK := BitVec 256) (MK := BitVec 256)
  (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
local notation "StT" => stTy (CK := BitVec 256) (MK := BitVec 256)
  (AD := Header Pt × LibsignalMsgPublicPart) (M := Plain ℓ) (C := LCt)
private theorem allGameQueries_encIdxBody (qR : ℕ) (la : Bool) (P_in : (FsPubG Pt ℓ).Domain → Prop)
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy (MMB).baseTy
      (.prod (.prod .nat (.prod (Ty.base (S := HybSig Pt ℓ) .ad) (Ty.base (S := HybSig Pt ℓ) .msg))) HsT)).denote)
    (hsrc : P_in (.inl (.inl (.inl (.inl (.inl (fig8PubAdOfV arg.1.2.1, arg.1.2.2)))))) ∨
      ∃ m0 m1, (arg.1.2.2 = m0 ∨ arg.1.2.2 = m1) ∧
        P_in (.inl (.inl (.inl (.inl (.inr (fig8PubAdOfV arg.1.2.1, m0, m1)))))))
    (ρ : cpcEnv (MMB).baseTy Γ) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (cpcEval MMB (encIdxBody LAead (lChainPRG C.F) 1 1 mSlot (fun ia => sampleIdealMulti C encT idOf ia)
        (some (otSpecialEncC LAead (lChainPRG C.F) 1 1 LIdeal 1))) (envCons (MMB).baseTy arg ρ)) := by
  intro mSlot; rcases arg with ⟨⟨i, a, msg⟩, st⟩
  have hsmp := multiMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  dsimp only [encIdxBody]
  refine cpc_ite _ (fun _ => cpc_qzero _ (fun _ => rfl) hsmp) fun _ =>
    cpc_ite _ (fun hlt => ?_) fun _ => cpc_qzero _ (fun _ => rfl) hsmp
  unfold cpeEval envCons at hlt
  dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hlt
  have hlt1 : i < mSlot + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hlt).1
  dsimp only [otSpecialEncC, callC]
  refine cpc_callC _ fun x hx => cpc_bind _ (cpc_query _ fun qv hqv => ?_) fun _ =>
    cpc_caseOpt _ (fun _ => cpc_qzero _ (fun _ => rfl) hsmp) fun _ _ => cpc_ret _
  unfold cpeEval envCons at hx hqv
  dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hx hqv
  subst hx; subst hqv; dsimp only [multiMacroBundle, Comp.eval, Env.get, slotOtccaTargetIface]
  exact allGameQueries_map_query_inr _ _ ⟨hlt1, hsrc⟩
private theorem allGameQueries_decIdxBody (qR : ℕ) (la : Bool) (P_in : (FsPubG Pt ℓ).Domain → Prop)
    {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy (MMB).baseTy
      (.prod (.prod (.opt (Ty.base (S := HybSig Pt ℓ) .msg))
        (.prod .nat (.prod (Ty.base (S := HybSig Pt ℓ) .ad) (Ty.base (S := HybSig Pt ℓ) .ct)))) HsT)).denote)
    (hsrc : P_in (.inl (.inr (fig8PubAdOfV arg.1.2.2.1, (arg.1.2.1, wireSaltCtOfV arg.1.2.2.2)))) ∨
      P_in (.inr (fig8PubAdOfV arg.1.2.2.1, (arg.1.2.1, wireSaltCtOfV arg.1.2.2.2))))
    (ρ : cpcEnv (MMB).baseTy Γ) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (cpcEval MMB (decIdxBody LAead (lChainPRG C.F) 1 1 mSlot
        (some (otSpecialDecC LAead (lChainPRG C.F) 1 1 LIdeal 1))) (envCons (MMB).baseTy arg ρ)) := by
  intro mSlot; rcases arg with ⟨⟨hint, i, a, e⟩, st⟩; dsimp only [decIdxBody]
  refine cpc_caseOpt _ (fun _ => cpc_ite _ (fun _ => cpc_ret _) fun _ =>
    cpc_ite _ (fun hlt => ?_) fun _ => cpc_ret _) fun _ _ => cpc_ret _
  unfold cpeEval envCons at hlt
  dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hlt
  have hlt1 : i < mSlot + 1 := of_decide_eq_true (Bool.and_eq_true_iff.mp hlt).1
  dsimp only [otSpecialDecC]; refine cpc_query _ fun qv hqv => ?_
  unfold cpeEval envCons at hqv
  dsimp only [compilePureExpr, Expr.eval, Expr.v0, mapPureVar, Env.get] at hqv
  subst hqv; dsimp only [multiMacroBundle, Comp.eval, Env.get, slotOtccaTargetIface]
  exact allGameQueries_map_query_inr _ _ ⟨hlt1, hsrc⟩
private theorem allGameQueries_receiveBody (jPos qR : ℕ) (la : Bool)
    (P_in : (FsPubG Pt ℓ).Domain → Prop) {Γ : List (Ty (HybSig Pt ℓ))}
    (arg : (mapTy (MMB).baseTy
      (.prod (.prod (.opt (Ty.base (S := HybSig Pt ℓ) .msg))
        (.prod (Ty.base (S := HybSig Pt ℓ) .ad) (.prod .nat (Ty.base (S := HybSig Pt ℓ) .ct)))) StT)).denote)
    (hsrc : P_in (.inl (.inr (fig8PubAdOfV arg.1.2.1, (arg.1.2.2.1, wireSaltCtOfV arg.1.2.2.2)))) ∨
      P_in (.inr (fig8PubAdOfV arg.1.2.1, (arg.1.2.2.1, wireSaltCtOfV arg.1.2.2.2))))
    (ρ : cpcEnv (MMB).baseTy Γ) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (cpcEval MMB (receiveBody LAead (lChainPRG C.F) 1 1 maxForwardJumps jPos mSlot la
        (some (otSpecialDecC LAead (lChainPRG C.F) 1 1 LIdeal 1))) (envCons (MMB).baseTy arg ρ)) := by
  intro mSlot; rcases arg with ⟨⟨hint, a, i, e⟩, s⟩
  have hsmp := multiMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  dsimp only [receiveBody, callC]
  refine cpc_ite _ (fun _ => cpc_bind _ (cpc_callC _ fun dArg hdArg => ?_)
    fun _ => cpc_caseOpt _ (fun _ => cpc_ret _) fun _ _ => cpc_ret _)
    fun _ => cpc_ite _ (fun _ => cpc_ret _) fun _ => cpc_ite _ (fun _ => cpc_ret _) fun _ =>
      cpc_bind _ (cpc_qzero _ (fun _ => rfl) hsmp) fun _ =>
        cpc_bind _ (cpc_callC _ fun dArg hdArg => ?_) fun _ =>
          cpc_caseOpt _ (fun _ => cpc_ret _) fun _ _ =>
            cpc_bind _ (cpc_callC _ fun _ _ => cpc_qzero _ (fun _ => rfl) hsmp) fun _ => cpc_ret _
  all_goals
    exact allGameQueries_decIdxBody C encT idOf qR la P_in dArg (by
      unfold cpeEval envCons at hdArg
      dsimp only [compilePureExpr, Expr.eval, Expr.v0, Expr.v1, mapPureVar, Env.get] at hdArg
      subst hdArg; exact hsrc) _
local macro "peelL" : tactic => `(tactic| refine cpc_caseSum_inl _ (by unfold cpeEval envCons envNil; rfl) ?_)
local macro "peelR" : tactic => `(tactic| refine cpc_caseSum_inr _ (by unfold cpeEval envCons envNil; rfl) ?_)
private theorem allGameQueries_hybHandlePre (qR : ℕ) (la : Bool)
    (P_in : (FsPubG Pt ℓ).Domain → Prop) (s : (mapTy (hybBaseTy (Pt := Pt) (ℓ := ℓ)) StT).denote)
    (t : (FsPubG Pt ℓ).Domain) (ht : P_in t) :
    let mSlot := if la then qR + (maxForwardJumps + 1) else qR
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      ((compilePureComp MMB
        (hybHandlePreC LAead (lChainPRG C.F) 1 1 maxForwardJumps qR mSlot mSlot la
          (fun ia => sampleIdealMulti C encT idOf ia)
          (some (otSpecialEncC LAead (lChainPRG C.F) 1 1 LIdeal 1))
          (some (otSpecialDecC LAead (lChainPRG C.F) 1 1 LIdeal 1)))).eval
        (.cons s (.cons ((fsaeadRatchetCodec ℓ Pt).qenc t) .nil))) := by
  intro mSlot
  have hsmp := multiMacroBundle_samp_queries_zero (Pt := Pt) (ℓ := ℓ) C encT idOf
  rcases t with (((((⟨a, m⟩ | ⟨a, m0, m1⟩) | ⟨⟩) | ⟨⟩) | ⟨a, c⟩) | ⟨a, c⟩) <;>
    refine allGameQueries_cpcEval_env2 MMB ?_ <;> dsimp only [hybHandlePreC, callC]
  · peelL
    refine cpc_bind _ (cpc_callC _ fun tArg htArg => ?_) fun _ => cpc_ret _
    dsimp only [transmitBody, callC]
    refine cpc_ite _ (fun _ => cpc_ret _) fun _ =>
      cpc_bind _ (cpc_qzero _ (fun _ => rfl) hsmp) fun _ =>
        cpc_bind _ (cpc_callC _ fun eArg heArg => ?_) fun _ => cpc_ret _
    exact allGameQueries_encIdxBody C encT idOf qR la P_in eArg (by
      have h1 : eArg.1.2.1 = fig8PubAdV a := by subst htArg heArg; unfold cpeEval envCons envNil; rfl
      have h2 : eArg.1.2.2 = m := by subst htArg heArg; unfold cpeEval envCons envNil; rfl
      rw [h1, h2, fig8PubAdOfV_fig8PubAdV]; exact Or.inl ht) _
  · peelR; peelL
    refine cpc_bind _ (cpc_callC _ fun cArg hcArg => ?_) fun _ => cpc_ret _
    dsimp only [challengeBody, callC]
    refine cpc_ite _ (fun _ => cpc_ret _) fun _ =>
      cpc_bind _ (cpc_qzero _ (fun _ => rfl) hsmp) fun _ =>
        cpc_bind _ (cpc_callC _ fun eArg heArg => ?_) fun _ => cpc_ret _
    exact allGameQueries_encIdxBody C encT idOf qR la P_in eArg (by
      have h1 : eArg.1.2.1 = fig8PubAdV a := by subst hcArg heArg; unfold cpeEval envCons envNil; rfl
      obtain ⟨b, h2⟩ : ∃ b : Bool, eArg.1.2.2 = if b then m1 else m0 :=
        ⟨_, by subst hcArg heArg; unfold cpeEval envCons envNil; rfl⟩
      rw [h1, h2, fig8PubAdOfV_fig8PubAdV]
      exact Or.inr ⟨m0, m1, by cases b <;> [exact Or.inl rfl; exact Or.inr rfl], ht⟩) _
  · peelR; peelR; peelL; exact cpc_qzero _ (fun _ => rfl) hsmp
  · peelR; peelR; peelR; peelL; exact cpc_qzero _ (fun _ => rfl) hsmp
  · peelR; peelR; peelR; peelR; peelL
    refine cpc_bind _ (cpc_callC _ fun dArg hdArg => ?_) fun _ => cpc_ret _
    dsimp only [deliverBody, callC]
    refine cpc_ite _ (fun _ => cpc_ret _) fun _ => cpc_caseOpt _ (fun _ => cpc_ret _) fun _ _ =>
      cpc_bind _ (cpc_callC _ fun rArg hrArg => ?_) fun _ => cpc_qzero _ (fun _ => rfl) hsmp
    exact allGameQueries_receiveBody C encT idOf mSlot qR la P_in rArg (by
      subst hdArg hrArg; unfold cpeEval envCons envNil
      change P_in (.inl (.inr (fig8PubAdOfV (fig8PubAdV a), (c.1, wireSaltCtOfV (wireSaltCtV c.2))))) ∨ _
      rw [fig8PubAdOfV_fig8PubAdV, wireSaltCtOfV_wireSaltCtV]; exact Or.inl ht) _
  · peelR; peelR; peelR; peelR; peelR
    refine cpc_bind _ (cpc_callC _ fun jArg hjArg => ?_) fun _ => cpc_ret _
    dsimp only [injectBody, callC]
    refine cpc_ite _ (fun _ => cpc_ret _) fun _ =>
      cpc_bind _ (cpc_callC _ fun rArg hrArg => ?_) fun _ => cpc_qzero _ (fun _ => rfl) hsmp
    exact allGameQueries_receiveBody C encT idOf mSlot qR la P_in rArg (by
      subst hjArg hrArg; unfold cpeEval envCons envNil
      change _ ∨ P_in (.inr (fig8PubAdOfV (fig8PubAdV a), (c.1, wireSaltCtOfV (wireSaltCtV c.2))))
      rw [fig8PubAdOfV_fig8PubAdV, wireSaltCtOfV_wireSaltCtV]; exact Or.inr ht) _
end Bodies

/-- Unified `SlotFromPub` characterization for `fsCostedRedsInst.multiRed` (`isAuth = false`)
and `multiRedAuth` (`isAuth = true`). -/
theorem fsMultiRedGen_slotFromPub (isAuth : Bool) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (la : Bool) (P_in : (FsPubG Pt ℓ).Domain → Prop)
    (X : FsPubAdv Pt ℓ) (hX : AllGameQueries (G := FsPubG Pt ℓ) P_in X) :
    AllGameQueries (G := SlotG Pt ℓ) (SlotFromPub P_in qR la)
      (evalTwoStage1 (let r := fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR
        if isAuth then r.multiRedAuth la else r.multiRed la) qR false (fun _ => X) ()) := by
  cases isAuth <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    dsimp only [fsCostedRedsInst, guardTwoStageRed] <;> split_ifs
  · exact allGameQueries_evalTwoStage1_of_handlePre (fsMultiRedAtomic (Pt := Pt) C ℓ encT idOf qR la)
      (fun _ => rfl) (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (allGameQueries_hybHandlePre C encT idOf qR la P_in)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun _ _ _ => allGameQueries_of_noQueryB (fun _ => rfl) _)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ) qR false (fun _ => X) () (fun _ => hX)
  · apply allGameQueries_evalTwoStage1_of_handlePre (P₁ := P_in) _ (fun _ => rfl)
      (hA := fun _ => hX) <;> intros <;> exact trivial
  · exact allGameQueries_evalTwoStage1_of_handlePre
      (fsMultiRedAuthAtomic (Pt := Pt) C ℓ encT idOf qR la) (fun _ => rfl)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (allGameQueries_hybHandlePre C encT idOf qR la P_in)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ)
      (fun _ _ _ => allGameQueries_of_noQueryB (fun _ => rfl) _)
      (fun ρ => allGameQueries_of_noQueryB (fun _ => rfl) ρ) qR false (fun _ => X) () (fun _ => hX)
  · apply allGameQueries_evalTwoStage1_of_handlePre (P₁ := P_in) _ (fun _ => rfl)
      (hA := fun _ => hX) <;> intros <;> exact trivial
omit [DecidableEq Pt] in
theorem slotFromPub_imp_natFit (qR : ℕ) (hqR : qR + maxForwardJumps + 2 ≤ 2 ^ w)
    (la : Bool) (q : (SlotG Pt ℓ).Domain)
    (hq : SlotFromPub (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc)
      qR la q) :
    natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc q := by
  have hm : (if la then qR + (maxForwardJumps + 1) else qR) + 1 ≤ 2 ^ w := by
    cases la <;> simp <;> omega
  rcases q with ⟨⟨i, a⟩, msg⟩ | ⟨⟨i, a⟩, ct⟩
  · rcases hq with ⟨hi, htr | ⟨m0, m1, _, hch⟩⟩ <;>
      (simp only [natFieldsFit, slotAdV, fig8PubAdV, Ty.NatLeavesFit] at *
       exact ⟨⟨lt_of_lt_of_le hi hm, by first | exact htr.1 | exact hch.1⟩, trivial⟩)
  · rcases hq with ⟨hi, hdl | hij⟩ <;>
      (simp only [natFieldsFit, slotAdV, fig8PubAdV, lctV, Ty.NatLeavesFit] at *
       exact ⟨⟨lt_of_lt_of_le hi hm, by first | exact hdl.1 | exact hij.1⟩, ⟨trivial, trivial⟩, trivial⟩)

/-- Unified `natFieldsFit w` preservation for `multiRed` / `multiRedAuth` on `fsCostedRedsInst`. -/
theorem fsMultiRedGen_pres_natFit (isAuth : Bool) (C : Crypto) (encT : Pt → PublicKey)
    (idOf : Party → IdentityKey) (qR : ℕ) (hqR : qR + maxForwardJumps + 2 ≤ 2 ^ w)
    (la : Bool) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ)
      (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (evalTwoStage1 (let r := fsCostedRedsInst C protoSignalCodec ℓ encT idOf qR
        if isAuth then r.multiRedAuth la else r.multiRed la) qR false (fun _ => X) ()) :=
  allGameQueries_mono (slotFromPub_imp_natFit qR hqR la)
    (fsMultiRedGen_slotFromPub isAuth C encT idOf qR la _ X hX)

/-- Session-level `dslMaps` corollary for `fs.multiRed` / `fs.multiRedAuth` under `RAMWidthOK`. -/
theorem sessionMultiRedGen_pres_natFit [Zero Pt] [SampleableType Pt] (isAuth : Bool)
    (ℓ w n : ℕ) (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt)
    (lam : Pt) (qep q : ℕ) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (la : Bool) (X : FsPubAdv Pt ℓ)
    (hX : AllGameQueries (G := FsPubG Pt ℓ)
      (natFieldsFit w (fsaeadRatchetCodec ℓ Pt).Q (fsaeadRatchetCodec ℓ Pt).qenc) X) :
    AllGameQueries (G := SlotG Pt ℓ)
      (natFieldsFit w (slotOtccaCodec ℓ Pt).Q (slotOtccaCodec ℓ Pt).qenc)
      (let m := (dslMaps q (v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT
        decT lam qep q)).fs
       if isAuth then m.multiRedAuth la X else m.multiRed la X) := by
  dsimp only [dslMaps, fsDslMaps]
  rw [v1SessionRedsHaltedClamped_fs (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q]
  cases isAuth <;>
    [exact fsMultiRedGen_pres_natFit false C encT (idsOf idA idB) (fsQ q)
      (le_of_lt (fsSlotBound_lt_two_pow_of_ramWidthOK hW)) la X hX;
     exact fsMultiRedGen_pres_natFit true C encT (idsOf idA idB) (fsQ q)
      (le_of_lt (fsSlotBound_lt_two_pow_of_ramWidthOK hW)) la X hX]
end MultiRed

end Computational.Proofs.WordRAM.Session.SessPresNatFitRestFs
