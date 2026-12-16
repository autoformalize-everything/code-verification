/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.SignalPqxdh.Security.FgGapDh1KeyPre -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhD -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhE -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhF -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkInv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.FgGapDhOpkInv -- proof-setup: allow-public-import
public import Computational.Proofs.SignalPqxdh.Security.SigHopB -- proof-setup: allow-public-import
import VCVio.EvalDist.Monad.Basic
import VCVio.OracleComp.EvalDist.Measure
import Computational.Proofs.SignalPqxdh.Security.FgGapDh
import Computational.Proofs.SignalPqxdh.Security.FgGapDhIkCoupling
import Computational.Proofs.SpecLemmas.SignalPqxdh.Game
import ProofLib.Solvers

/-!
# One-Key `GapDhWithSign` Couplings (Cases A, B, C, and D)

**Checked by Lean.** Proves the per-slot `GapDhWithSign` bounds for all four DH legs in the
one-key model: Case A (`DH1 = CDH(ik_U*, spk_V*)`), Case B (`DH2 = CDH(ek_U*, ik_V*)`),
Case C (`DH3 = CDH(ek_U*, spk_V*)`), and Case D (`DH4 = CDH(ek_U*, opk_V*)`).
-/

public section

set_option autoImplicit false

open scoped ENNReal
open MeasureTheory
open OracleSpec OracleComp
open SignalPqxdh SignalPqxdh.Security SignalPqxdh.Security.FgGapDh SignalPqxdh.Security.FgGapDh1Key
open Proofs.SignalPqxdh.Security
open Proofs.SignalPqxdh.Security.FgGapDh
open Proofs.SignalPqxdh.Security.FgGapDh.Ik
open Proofs.SignalPqxdh.Security.FgGapDh.Opk

namespace Proofs.SignalPqxdh.Security.FgGapDh1Key

/-! ## Shared One-Key Auxiliaries and Unified Step Couplings -/

private def PreStepPreserves1KeyAux {S : Setup} (hst hst' : KeyIndFgCutoffState S) : Prop :=
  ((∀ kv ∈ hst.base.principals, kv.2.secIKAsign = kv.2.secIKA0) →
    ∀ kv ∈ hst'.base.principals, kv.2.secIKAsign = kv.2.secIKA0) ∧
  (∀ k, (bundleSignedMessages k hst.base.spkBundles).length ≤
    (bundleSignedMessages k hst'.base.spkBundles).length)

private theorem preStepPreserves1KeyAux_of_eq {S : Setup} {hst hst' : KeyIndFgCutoffState S}
    (hP : hst'.base.principals = hst.base.principals) (hS : hst'.base.spkBundles = hst.base.spkBundles) :
    PreStepPreserves1KeyAux hst hst' :=
  ⟨fun h kv hkv => h kv (hP ▸ hkv), fun _ => hS ▸ Nat.le_refl _⟩

private theorem pqxdhKeyIndFgPreImpl_preserves_1KeyAux_of_ne_initPrin {S : Setup}
    (useDh1 : Bool) (targetIdx targetSpkIdx : ℕ) (optU optV : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hq : ∀ u, q ≠ .initPrin u) (hst : KeyIndFgCutoffState S) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImpl useDh1 targetIdx targetSpkIdx optU optV S P q).run hst),
      PreStepPreserves1KeyAux hst x.2 := fun x hx =>
  mem_support_pqxdhKeyIndFgPreImpl_elim useDh1 targetIdx targetSpkIdx optU optV P q hst x hx
    (fun hP hS _ _ => preStepPreserves1KeyAux_of_eq hP hS)
    (fun u _ hEq _ _ => absurd hEq (hq u))
    (fun u _ _ _ _ hB => ⟨fun hSec kv hkv => by
      rw [hB] at hkv; rcases List.mem_map.mp hkv with ⟨⟨idx, e⟩, heMem, hMapEq⟩
      by_cases hIdx : (idx == u.val) = true <;>
        simp only [hIdx, ↓reduceIte, Bool.false_eq_true] at hMapEq <;>
        (subst hMapEq; exact hSec (idx, e) heMem),
      fun _ => by rw [hB]⟩)
    (fun u j _ _ _ _ _ hB => ⟨fun hSec kv hkv => hSec kv (by rw [hB] at hkv; exact hkv),
      fun k => by
        rw [hB]; by_cases hku : u.val = k
        · subst hku; rw [bundleSignedMessages_cons_eq, List.length_cons, List.length_cons]; bound_solve
        · rw [bundleSignedMessages_cons_of_ne k u.val j.val _ _ (beq_eq_false_iff_ne.mpr hku)]⟩)
    (fun _ _ _ _ _ _ _ hB => preStepPreserves1KeyAux_of_eq (by rw [hB]) (by rw [hB]))
    (fun _ _ _ hB => preStepPreserves1KeyAux_of_eq (by rw [hB]) (by rw [hB]))
    (fun _ _ _ hP hS _ _ => preStepPreserves1KeyAux_of_eq hP hS)
    (fun _ _ _ _ _ hP hS _ _ => preStepPreserves1KeyAux_of_eq hP hS)
    (fun _ _ hB => ⟨fun h kv hkv => h kv (by rw [hB] at hkv; exact hkv),
      fun _ => by rw [hB, bundleSignedMessages_map_revealed]⟩)

private theorem mem_support_fgPreInitPrin1Key_elim {S : Setup} (useDh1 : Bool) (tIdx : ℕ)
    (optSk : Option Bytes) (P : Primitives) (u : Fin S.N_id) (hst : KeyIndFgCutoffState S)
    (x : KeyIndResponse × KeyIndFgCutoffState S)
    (hx : x ∈ support ((liftFgBase (fgPreInitPrin1Key useDh1 tIdx optSk S P u)).run hst))
    {Φ : Prop} (hSame : x.2.base = hst.base → Φ)
    (hCons : hst.base.principals.any (fun (idx, _) => idx == u.val) = false →
      ∀ sk, sk ∈ support (match optSk with
        | some s => if useDh1 && (u.val == tIdx) then pure s else sampleScalar32
        | none => sampleScalar32) →
      let entry : PrincipalEntry := {
        secIKA0 := sk, ikAPk := P.x25519Base sk,
        secIKAsign := sk, ikSignPk := P.x25519Base sk, corrupted := false }
      x.2.base = { hst.base with principals := (u.val, entry) :: hst.base.principals } → Φ) : Φ := by
  unfold fgPreInitPrin1Key at hx
  have hb := (mem_support_liftFgBase _ hst x hx).1
  simp only [StateT.run_bind, StateT.run_get, pure_bind] at hb; revert hb
  cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
  · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind, MonadAttach.mem_support_bind,
      support_pure, Set.mem_singleton_iff]
    rintro ⟨sk, hSk, hEq⟩; exact hCons hAny sk hSk (Prod.mk.inj hEq).2
  · simp only [↓reduceIte, StateT.run_pure, support_pure, Set.mem_singleton_iff]
    intro hEq; exact hSame (Prod.mk.inj hEq).2

private theorem fgStepCoupling_1Key_tgtPrin {S : Setup} {b : QueryBudget} {P : Primitives}
    (useDh1 : Bool) (targetIdx tIdx bIdx : ℕ) (skTgt : Bytes) (hSkTgt : skTgt.length = 32)
    (optU optV : Option Bytes) (U V : Bytes)
    (preImpl : QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (simImpl : QueryImpl (keyIndSpec S) (StateT (FgKeyInd1KeySimState S) ProbComp))
    (ghostImpl : QueryImpl (keyIndSpec S) (StateT (FgKeyIndSimState S) ProbComp))
    (dead : KeyIndFgCutoffState S → Bool)
    (GhostInv : ℕ → KeyIndFgCutoffState S → FgKeyIndSimState S → Prop)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDead : dead hst = false)
    (hInv : ∃ stGhost, st.sim = clearTargetSecIKAsign tIdx stGhost ∧ GhostInv (rem + 1) hst stGhost ∧
      2 * min S.N_spk_tot S.N_recv ≤ (bundleSignedMessages tIdx hst.base.spkBundles).length + 2 * st.sigBudget ∧
      (∀ kv ∈ hst.base.principals, kv.2.secIKAsign = kv.2.secIKA0))
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeySimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', dead hst' = false →
      (∃ stG', st'.sim = clearTargetSecIKAsign tIdx stG' ∧ GhostInv rem hst' stG' ∧
        2 * min S.N_spk_tot S.N_recv ≤ (bundleSignedMessages tIdx hst'.base.spkBundles).length + 2 * st'.sigBudget ∧
        (∀ kv ∈ hst'.base.principals, kv.2.secIKAsign = kv.2.secIKA0)) →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', dead hst' = true → 𝒟[k1 (r, hst')] {true} = 0)
    (hDelPre : isDelegatedQuery1Key tIdx q = true →
      preImpl q = pqxdhKeyIndFgPreImpl useDh1 targetIdx bIdx optU optV S P q)
    (hDelSim : isDelegatedQuery1Key tIdx q = true →
      (simImpl q).run st = (fgKeyIndStepPure P P.isValidDhTriple useDh1 targetIdx bIdx S b.q_total U V q st.sim >>=
        fun p => pure (p.1, { st with sim := p.2 })))
    (hDelGhost : isDelegatedQuery1Key tIdx q = true → ∀ stG,
      (ghostImpl q).run stG = fgKeyIndStepPure P P.isValidDhTriple useDh1 targetIdx bIdx S b.q_total U V q stG)
    (hVSync : ∀ vSk, optV = some vSk → vSk.length = 32 ∧ V = P.x25519Base vSk)
    (hNoV : optV = none → ∀ u j, (FgGapDh.spkBundleFlatIdx S u j == bIdx) = false)
    (hGhostProps : ∀ stG, GhostInv (rem + 1) hst stG →
      GhostInv rem hst stG ∧ ValidSpkBundles S hst.base.spkBundles ∧
      (∀ kv ∈ hst.base.principals, (kv.1 == tIdx) = true → kv.2.secIKA0 = skTgt) ∧
      (∀ uVal, stG.base.principals.any (fun (i, _) => i == uVal) = hst.base.principals.any (fun (i, _) => i == uVal)) ∧
      (∀ uVal, stG.base.principals.find? (fun (i, _) => i == uVal) =
        (hst.base.principals.find? (fun (i, _) => i == uVal)).map (fun (i, e) => (i, erasePrincipalEntryFg tIdx i e))) ∧
      (∀ k, stG.base.spkBundles.any (fun (i, _) => i == k) = hst.base.spkBundles.any (fun (i, _) => i == k)))
    (hInitNext : ∀ stG (u : Fin S.N_id) sk, GhostInv (rem + 1) hst stG →
      hst.base.principals.any (fun (i, _) => i == u.val) = false → sk.length = 32 →
      ((u.val == tIdx) = true → sk = skTgt) →
      let mkE (s : Bytes) : PrincipalEntry := {
        secIKA0 := s, ikAPk := P.x25519Base sk, secIKAsign := sk, ikSignPk := P.x25519Base sk, corrupted := false }
      let hst' : KeyIndFgCutoffState S :=
        { hst with base := { hst.base with principals := (u.val, mkE sk) :: hst.base.principals } }
      let stG' : FgKeyIndSimState S := { stG with base := { stG.base with
        principals := (u.val, mkE (if u.val == tIdx then [] else sk)) :: stG.base.principals } }
      dead hst' = false ∧ GhostInv rem hst' stG')
    (hCorruptDead : ∀ stG (u : Fin S.N_id) u0 entry, GhostInv (rem + 1) hst stG → (u.val == tIdx) = true →
      hst.base.principals.find? (fun (i, _) => i == u.val) = some (u0, entry) →
      dead { hst with base := { hst.base with principals := hst.base.principals.map (fun (i, e) =>
        if i == u.val then (i, { e with corrupted := true }) else (i, e)) } } = true)
    (hSpkNext : ∀ stG (u : Fin S.N_id) (j : Fin S.N_recv) spkSk rSpk seedKem rPq, GhostInv (rem + 1) hst stG →
      hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) = false → spkSk.length = 32 →
      (∀ vSk, optV = some vSk → (FgGapDh.spkBundleFlatIdx S u j == bIdx) = true → spkSk = vSk) →
      let mkB (s : Bytes) : SpkBundleEntry := {
        spkSk := s, spkPk := P.x25519Base spkSk,
        spkSig := P.sigSign skTgt (encodeEC (P.x25519Base spkSk)) rSpk,
        pqspkSk := (P.kemKeyGen seedKem).2, pqspkPk := (P.kemKeyGen seedKem).1,
        pqspkSig := P.sigSign skTgt (encodeKEM (P.kemKeyGen seedKem).1) rPq }
      let hst' : KeyIndFgCutoffState S :=
        { hst with base := { hst.base with spkBundles := ((u.val, j.val), mkB spkSk) :: hst.base.spkBundles } }
      let stG' : FgKeyIndSimState S := { stG with base := { stG.base with
        spkBundles := ((u.val, j.val), mkB (if FgGapDh.spkBundleFlatIdx S u j == bIdx then [] else spkSk)) :: stG.base.spkBundles } }
      dead hst' = false → GhostInv rem hst' stG')
    (hGhostStep : isDelegatedQuery1Key tIdx q = true → ∀ stG, GhostInv (rem + 1) hst stG →
      ∀ k1' k2',
        (∀ r hst' stG', dead hst' = false → GhostInv rem hst' stG' →
          𝒟[k1' (r, hst')] {true} ≤ 𝒟[k2' (r, stG')] {true}) →
        (∀ r hst', dead hst' = true → 𝒟[k1' (r, hst')] {true} = 0) →
        𝒟[(preImpl q).run hst >>= k1'] {true} ≤ 𝒟[(ghostImpl q).run stG >>= k2'] {true})
    (hInitPre : ∀ u, preImpl (.initPrin u) = liftFgBase (fgPreInitPrin1Key true tIdx (some skTgt) S P u) := by intros; rfl)
    (hInitSim : ∀ u s, (simImpl (.initPrin u)).run s = fgInitPrin1KeyPure P true tIdx (P.x25519Base skTgt) u s := by intros; rfl)
    (hCorruptPre : ∀ u, (u.val == tIdx) = true →
      preImpl (.corruptIK u) = pqxdhKeyIndFgPreImpl useDh1 targetIdx bIdx optU optV S P (.corruptIK u) := by intros; rfl)
    (hCorruptSim : ∀ u s, (u.val == tIdx) = true →
      (simImpl (.corruptIK u)).run s =
        (fgKeyIndStepPure P P.isValidDhTriple useDh1 targetIdx bIdx S b.q_total U V (.corruptIK u) s.sim >>=
          fun p => pure (p.1, { s with sim := p.2 })) := by intros; rfl)
    (hSpkPre : ∀ u j, (u.val == tIdx) = true →
      preImpl (.genSPK u j) = liftFgBase (fgPreGenSPK bIdx optV S P u j) := by intros; rfl)
    (hSpkSim : ∀ u j s, (u.val == tIdx) = true →
      (simImpl (.genSPK u j)).run s =
        fgGenSPK1KeyPure P skTgt P.isValidDhTriple true tIdx useDh1 targetIdx bIdx S b.q_total U V u j s := by intros; rfl) :
    𝒟[(preImpl q).run hst >>= k1] {true} ≤ 𝒟[(simImpl q).run st >>= k2] {true} := by
  rcases hInv with ⟨stGhost, hSimEq, hGhostInv, hBudget, hSecEq⟩
  rcases hGhostProps stGhost hGhostInv with ⟨hGhostRem, hValidSpk, hPrinsTgt, hPrinAnyG, hPrinFindG, hSpkAnyG⟩
  have hUnch : 𝒟[k1 (.noneResp, hst)] {true} ≤ 𝒟[k2 (.noneResp, st)] {true} :=
    hCont .noneResp hst st hDead ⟨stGhost, hSimEq, hGhostRem, hBudget, hSecEq⟩
  have hPrinFind : ∀ uVal, st.sim.base.principals.find? (fun (idx, _) => idx == uVal) =
      ((hst.base.principals.find? (fun (idx, _) => idx == uVal)).map
        (fun (idx, e) => (idx, erasePrincipalEntryFg tIdx idx e))).map
        (fun (idx, e) => (idx, clearTargetPrinSecSign tIdx idx e)) := fun uVal => by
    rw [hSimEq, clearTargetSecIKAsign_base_principals, find?_idx_map_clearTargetPrinSecSign, hPrinFindG]
  have hQCases : (∃ u, q = .initPrin u) ∨ (∃ u, q = .corruptIK u ∧ (u.val == tIdx) = true) ∨
      (∃ u j, q = .genSPK u j ∧ (u.val == tIdx) = true) ∨
      (isDelegatedQuery1Key tIdx q = true ∧ ∀ u, q ≠ .initPrin u) := by
    cases q with
    | initPrin u => exact Or.inl ⟨u, rfl⟩
    | corruptIK u =>
      by_cases h : (u.val == tIdx) = true
      · exact Or.inr (Or.inl ⟨u, rfl, h⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨by simp [isDelegatedQuery1Key, h], fun _ hc => by cases hc⟩))
    | genSPK u j =>
      by_cases h : (u.val == tIdx) = true
      · exact Or.inr (Or.inr (Or.inl ⟨u, j, rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨by simp [isDelegatedQuery1Key, h], fun _ hc => by cases hc⟩))
    | _ => exact Or.inr (Or.inr (Or.inr ⟨rfl, fun _ hc => by cases hc⟩))
  rcases hQCases with ⟨u, rfl⟩ | ⟨u, rfl, hTgt⟩ | ⟨u, j, rfl, hTgt⟩ | ⟨hDel, hNeInit⟩
  · rw [hInitPre, hInitSim]
    have hPrinAnyEq : st.sim.base.principals.any (fun (i, _) => i == u.val) =
        hst.base.principals.any (fun (i, _) => i == u.val) := by
      rw [hSimEq, clearTargetSecIKAsign_base_principals, List.any_map]; exact hPrinAnyG u.val
    unfold fgPreInitPrin1Key liftFgBase fgInitPrin1KeyPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, Bool.true_and, hPrinAnyEq, bind_assoc, pure_bind]
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    swap; · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
      StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
    refine evalDist_bind_preSim_optScalar P (u.val == tIdx) (some skTgt) (P.x25519Base skTgt)
      (fun _ h => by cases h; exact ⟨hSkTgt, rfl⟩) (fun h => nomatch h) fun _ sk _ hLen hPkEq hSimEq' hEqT => ?_
    rw [hPkEq, hSimEq']
    obtain ⟨hD', hG'⟩ := hInitNext stGhost u sk hGhostInv hAny hLen (hEqT skTgt rfl)
    refine hCont _ _ _ hD' ⟨_, ?_, hG', hBudget, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ rfl) (hSecEq kv)⟩
    rw [hSimEq]; dsimp only [clearTargetSecIKAsign, clearTargetSecIKAsignBase, clearTargetPrinSecSign, List.map]
    by_cases hI : u.val = tIdx <;> simp [hI]
  · rw [hCorruptPre u hTgt, hCorruptSim u st hTgt]
    unfold pqxdhKeyIndFgPreImpl pqxdhKeyIndFgImpl pqxdhKeyIndImpl liftFgBase fgKeyIndStepPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, hPrinFind u.val, bind_assoc, pure_bind]
    cases hF : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnch
    | some p =>
      rcases p with ⟨u0, entry⟩; simp only [StateT.run_bind, StateT.run_set, StateT.run_pure, pure_bind]
      rw [hDeadCont _ _ (hCorruptDead stGhost u u0 entry hGhostInv hTgt hF)]; exact zero_le
  · rw [hSpkPre u j hTgt, hSpkSim u j st hTgt]
    have hSpkAnyEq : st.sim.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) =
        hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val)) := by
      rw [hSimEq, clearTargetSecIKAsign_base_spkBundles, hSpkAnyG]
    unfold fgPreGenSPK liftFgBase fgGenSPK1KeyPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, Bool.true_and, hTgt, ↓reduceIte,
      hSpkAnyEq, hPrinFind u.val, bind_assoc, pure_bind]
    cases hAny : hst.base.spkBundles.any (fun (k, _) => k == (u.val, j.val))
    swap; · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hUnch
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hFP : hst.base.principals.find? (fun (idx, _) => idx == u.val) with
    | none => dsimp only [Option.map]; simp only [StateT.run_pure, pure_bind]; exact hUnch
    | some p =>
      rcases p with ⟨u0, uEntry⟩; dsimp only [Option.map]
      simp only [clearTargetPrinSecSign_ikAPk, erasePrincipalEntryFg_ikAPk]
      have huEq : u.val = tIdx := beq_iff_eq.mp hTgt
      have hLenPlus2 : (bundleSignedMessages tIdx hst.base.spkBundles).length + 2 ≤ 2 * min S.N_spk_tot S.N_recv := by
        rw [← huEq]
        exact bundleSignedMessages_length_add_two_le S u j
          { spkSk := [], spkPk := [], spkSig := [], pqspkSk := [], pqspkPk := [], pqspkSig := [] }
          hst.base.spkBundles hValidSpk hAny
      have hBudZeroF : (st.sigBudget == 0) = false := by
        cases hEq0 : (st.sigBudget == 0) with
        | false => rfl
        | true => have := beq_iff_eq.mp hEq0; bound_solve
      have hu0Eq : u0 = u.val := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == u.val) hFP)
      have hSignEq : uEntry.secIKAsign = skTgt := by
        rw [hSecEq (u0, uEntry) (List.mem_of_find?_eq_some hFP), hPrinsTgt (u0, uEntry) (List.mem_of_find?_eq_some hFP) (hu0Eq ▸ hTgt)]
      simp only [hBudZeroF, Bool.false_eq_true, ↓reduceIte, hSignEq, StateT.run_bind, StateT.run_monadLift,
        monadLift_self, StateT.run_set, StateT.run_pure, sampleKemKeyGen, bind_assoc, pure_bind]
      refine evalDist_bind_preSim_optScalar P (FgGapDh.spkBundleFlatIdx S u j == bIdx) optV V hVSync (fun h => hNoV h u j)
        fun _ spkSk _ hLen hPkEq hSimEq' hEqV => ?_
      refine evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rSpk _ =>
        evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun seedKem _ =>
        evalDist_bind_true_mono_of_support sampleRandom64 _ _ fun rPq _ => ?_
      rw [hPkEq, hSimEq']
      cases hD' : dead { hst with base := { hst.base with spkBundles := ((u.val, j.val), _) :: hst.base.spkBundles } } with
      | true => rw [hDeadCont _ _ hD']; exact zero_le
      | false =>
        refine hCont _ _ _ hD' ⟨_, by rw [hSimEq]; rfl, hSpkNext stGhost u j spkSk rSpk seedKem rPq hGhostInv hAny hLen hEqV hD', ?_, hSecEq⟩
        dsimp only; rw [huEq, bundleSignedMessages_cons_eq, List.length_cons, List.length_cons]; bound_solve
  · have hSimDel : (simImpl q).run st = ((ghostImpl q).run stGhost >>= fun p => pure (p.1, { st with sim := clearTargetSecIKAsign tIdx p.2 })) := by
      rw [hDelSim hDel, hDelGhost hDel stGhost, hSimEq,
        fgKeyIndStepPure_clearTargetSecIKAsign P P.isValidDhTriple useDh1 targetIdx bIdx tIdx S b.q_total U V q hDel stGhost]
      simp only [bind_assoc, pure_bind]
    rw [hSimDel]; simp only [bind_assoc, pure_bind]
    let k1' : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool :=
      open scoped Classical in fun p => if PreStepPreserves1KeyAux hst p.2 then k1 p else pure false
    rw [OracleComp.evalDist_bind_congr_of_support _ k1 k1' fun x hx => by
      have hAux := pqxdhKeyIndFgPreImpl_preserves_1KeyAux_of_ne_initPrin useDh1 targetIdx bIdx optU optV P q hNeInit hst x (hDelPre hDel ▸ hx)
      simp only [k1', hAux, ↓reduceIte]]
    exact hGhostStep hDel stGhost hGhostInv k1' _
      (fun r hst' stG' hD' hG' => by
        by_cases hAux : PreStepPreserves1KeyAux hst hst'
        · simp only [k1', hAux, ↓reduceIte]
          exact hCont r hst' _ hD' ⟨stG', rfl, hG', by have := hAux.2 tIdx; bound_solve, hAux.1 hSecEq⟩
        · simp only [k1', hAux, ↓reduceIte]; simp)
      (fun r hst' hD' => by
        by_cases hAux : PreStepPreserves1KeyAux hst hst'
        · simp only [k1', hAux, ↓reduceIte]; exact hDeadCont r hst' hD'
        · simp only [k1', hAux, ↓reduceIte]; simp)

private theorem fgStepCoupling_1Key_nonTgt {S : Setup} {P : Primitives}
    (tIdx : ℕ) (optSk : Option Bytes) (Up : Bytes)
    (preImpl : QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (simImpl : QueryImpl (keyIndSpec S) (StateT (FgKeyInd1KeySimState S) ProbComp))
    (ghostImpl : QueryImpl (keyIndSpec S) (StateT (FgKeyIndSimState S) ProbComp))
    (dead : KeyIndFgCutoffState S → Bool)
    (GhostInv : ℕ → KeyIndFgCutoffState S → FgKeyIndSimState S → Prop)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDead : dead hst = false)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeySimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', dead hst' = false → GhostInv rem hst' st'.sim →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hPrinEq : st.sim.base.principals = hst.base.principals)
    (hRem : GhostInv rem hst st.sim)
    (hInitNext : ∀ (u : Fin S.N_id) sk, hst.base.principals.any (fun (i, _) => i == u.val) = false → sk.length = 32 →
      let entry : PrincipalEntry := {
        secIKA0 := sk, ikAPk := P.x25519Base sk, secIKAsign := sk, ikSignPk := P.x25519Base sk, corrupted := false }
      let hst' : KeyIndFgCutoffState S :=
        { hst with base := { hst.base with principals := (u.val, entry) :: hst.base.principals } }
      dead hst' = false ∧
        GhostInv rem hst' { st.sim with base := { st.sim.base with principals := (u.val, entry) :: st.sim.base.principals } })
    (hNeStep : (∀ u, q ≠ .initPrin u) →
      (simImpl q).run st = ((ghostImpl q).run st.sim >>= fun p => pure (p.1, { st with sim := p.2 })) ∧
      (∀ k2', (∀ r hst' sim', dead hst' = false → GhostInv rem hst' sim' →
          𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2' (r, sim')] {true}) →
        𝒟[(preImpl q).run hst >>= k1] {true} ≤ 𝒟[(ghostImpl q).run st.sim >>= k2'] {true}))
    (hInitPre : ∀ u, preImpl (.initPrin u) = liftFgBase (fgPreInitPrin1Key false tIdx optSk S P u) := by intros; rfl)
    (hInitSim : ∀ u s, (simImpl (.initPrin u)).run s = fgInitPrin1KeyPure P false tIdx Up u s := by intros; rfl) :
    𝒟[(preImpl q).run hst >>= k1] {true} ≤ 𝒟[(simImpl q).run st >>= k2] {true} := by
  have hCases : (∃ u, q = .initPrin u) ∨ (∀ u, q ≠ .initPrin u) := by
    cases q with | initPrin u => exact Or.inl ⟨u, rfl⟩ | _ => exact Or.inr fun _ h => by cases h
  rcases hCases with ⟨u, rfl⟩ | hNe
  · rw [hInitPre, hInitSim, fgPreInitPrin1Key_false_eq]
    have hAnyEq : st.sim.base.principals.any (fun (idx, _) => idx == u.val) = hst.base.principals.any (fun (idx, _) => idx == u.val) := by rw [hPrinEq]
    unfold pqxdhKeyIndImpl1KeyReal liftFgBase fgInitPrin1KeyPure
    simp only [StateT_run_mk, StateT.run_bind, StateT.run_get, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hAnyEq, bind_assoc, pure_bind]
    cases hAny : hst.base.principals.any (fun (idx, _) => idx == u.val)
    · simp only [Bool.false_eq_true, ↓reduceIte, StateT.run_bind, StateT.run_monadLift, monadLift_self,
        StateT.run_set, StateT.run_pure, bind_assoc, pure_bind]
      refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun sk hSk => ?_
      obtain ⟨hD', hG'⟩ := hInitNext u sk hAny (length_of_mem_support_sampleScalar32 hSk)
      exact hCont _ _ _ hD' hG'
    · simp only [↓reduceIte, StateT.run_pure, pure_bind]; exact hCont .noneResp hst st hDead hRem
  · obtain ⟨hSimEq, hStep⟩ := hNeStep hNe
    rw [hSimEq]; simp only [bind_assoc, pure_bind]
    exact hStep _ fun r hst' sim' hD' hG' => hCont r hst' { st with sim := sim' } hD' hG'

private theorem prob_badKeyIndFg_1Key_le_core {S : Setup} {b : QueryBudget} {P : Primitives}
    {A : BoundedAdv (KeyIndAdversary S) b} (adv : GapDhWithSignAdv)
    (preImpl : Bytes → Bytes → QueryImpl (keyIndSpec S) (StateT (KeyIndFgCutoffState S) ProbComp))
    (stepGdh : Bytes → Bytes → (q : KeyIndQuery S) → FgKeyInd1KeySimState S →
      OracleComp GdhSignSimSpec ((keyIndSpec S).Range q × FgKeyInd1KeySimState S))
    (stepPure : Bytes → Bytes → Bytes → (q : KeyIndQuery S) → FgKeyInd1KeySimState S →
      ProbComp ((keyIndSpec S).Range q × FgKeyInd1KeySimState S))
    (extGdh : Bytes → Bytes → FgKeyInd1KeySimState S → OracleComp GdhSimSpec Bytes)
    (extPure : Bytes → Bytes → FgKeyInd1KeySimState S → Bytes)
    (badPred : KeyIndFgCutoffState S → Bool)
    (dead : Bytes → Bytes → KeyIndFgCutoffState S → Bool)
    (inv : ∀ uSk vSk, uSk.length = 32 → vSk.length = 32 → ℕ → KeyIndFgCutoffState S → FgKeyInd1KeySimState S → Prop)
    (hStepGdh : ∀ u U V q st, simulateQ (gapDhWithSignFullImpl P u P.isValidDhTriple) (stepGdh U V q st) = stepPure u U V q st)
    (hExtGdh : ∀ U V st, simulateQ (gapDhFullImpl P P.isValidDhTriple) (extGdh U V st) = pure (extPure U V st))
    (hPre : 𝒟[do
          let uSk ← sampleScalar32
          let vSk ← sampleScalar32
          let secb ← $ᵗ Bool
          let (_, finalHst) ← (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
            (StateT (KeyIndFgCutoffState S) ProbComp) + preImpl uSk vSk) A.1.run).run (KeyIndFgCutoffState.empty S secb)
          pure (badPred finalHst)] =
      𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x => pure (badPred x.2.2)])
    (hPres : ∀ uSk vSk (_ : uSk.length = 32) (_ : vSk.length = 32) q s1,
      dead uSk vSk s1 = true → ∀ x ∈ support ((preImpl uSk vSk q).run s1), dead uSk vSk x.2 = true)
    (hStep : ∀ uSk vSk (hu : uSk.length = 32) (hv : vSk.length = 32) q rem s1 s2,
      dead uSk vSk s1 = false → inv uSk vSk hu hv (rem + 1) s1 s2 →
      ∀ k1 k2,
        (∀ r s1' s2', dead uSk vSk s1' = false → inv uSk vSk hu hv rem s1' s2' →
          𝒟[k1 (r, s1')] {true} ≤ 𝒟[k2 (r, s2')] {true}) →
        (∀ r s1', dead uSk vSk s1' = true → 𝒟[k1 (r, s1')] {true} = 0) →
        𝒟[(preImpl uSk vSk q).run s1 >>= k1] {true} ≤
        𝒟[(StateT.mk (stepPure uSk (P.x25519Base uSk) (P.x25519Base vSk) q)).run s2 >>= k2] {true})
    (hDeadBad : ∀ uSk vSk (_ : uSk.length = 32) (_ : vSk.length = 32) s1, dead uSk vSk s1 = true → badPred s1 = false)
    (hTerm : ∀ uSk vSk (hu : uSk.length = 32) (hv : vSk.length = 32) (_ : Bool) rem s1 s2,
      dead uSk vSk s1 = false → inv uSk vSk hu hv rem s1 s2 →
      𝒟[(pure (badPred s1) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (extPure (P.x25519Base uSk) (P.x25519Base vSk) s2) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true})
    (hEmpty : ∀ uSk vSk (hu : uSk.length = 32) (hv : vSk.length = 32) secb,
      inv uSk vSk hu hv b.q_total (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeySimState.empty S secb))
    (hRun : ∀ U V, adv.run U V = (do
      let secb ← unifGdhSign ($ᵗ Bool)
      let (_, finalSt) ← runWithGdhSignStep (stepGdh U V) A.1.run (FgKeyInd1KeySimState.empty S secb)
      liftGdhToSign (extGdh U V finalSt)) := by intros; rfl) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x => pure (badPred x.2.2)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 adv := by
  unfold GapDhWithSignReal GapDhWithSign
  refine ENNReal.toReal_mono (MeasureTheory.measure_ne_top _ _) ?_
  rw [← hPre, gapDhWithSignExp_fgKeyInd1Key_eq_gen P P.isValidDhTriple P.pow8 S A.1 stepGdh stepPure extGdh extPure adv hRun hStepGdh hExtGdh]
  refine evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun uSk huSk =>
    evalDist_bind_true_mono_of_support sampleScalar32 _ _ fun vSk hvSk =>
    evalDist_bind_true_mono_of_support ($ᵗ Bool) _ _ fun secb _ => ?_
  have hu := length_of_mem_support_sampleScalar32 huSk
  have hv := length_of_mem_support_sampleScalar32 hvSk
  exact evalDist_simulateQ_le_of_step_or_dead (dead uSk vSk) (inv uSk vSk hu hv)
    (preImpl uSk vSk) (fun q => StateT.mk (stepPure uSk (P.x25519Base uSk) (P.x25519Base vSk) q))
    (hPres uSk vSk hu hv) (hStep uSk vSk hu hv) (fun p => pure (badPred p.2))
    (fun p => pure (P.pow8 (extPure (P.x25519Base uSk) (P.x25519Base vSk) p.2) == P.pow8 (P.x25519 uSk (P.x25519Base vSk))))
    (fun _ s1 hD => by simp [hDeadBad uSk vSk hu hv s1 hD]) (hTerm uSk vSk hu hv)
    A.1.run b.q_total (QueryBounded.keyInd_total A.2)
    (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeySimState.empty S secb) (hEmpty uSk vSk hu hv secb)

theorem spkTargetRevealed_eq_of_spkBundles_eq {S : Setup} (bIdx : ℕ)
    {hst1 hst2 : KeyIndFgCutoffState S} (hSpk : hst2.base.spkBundles = hst1.base.spkBundles) :
    spkTargetRevealed bIdx hst2 = spkTargetRevealed bIdx hst1 := by
  unfold spkTargetRevealed
  have hIff : hasFiredSpk S bIdx hst2 ↔ hasFiredSpk S bIdx hst1 := by unfold hasFiredSpk; rw [hSpk]
  by_cases h1 : hasFiredSpk S bIdx hst1
  · rw [decide_eq_true (hIff.mpr h1), decide_eq_true h1, hSpk]
  · rw [decide_eq_false (fun h2 => h1 (hIff.mp h2)), decide_eq_false h1, hSpk]

theorem pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin {S : Setup} (useDh1 : Bool)
    (sIdx bIdx : ℕ) (optU optV : Option Bytes) (P : Primitives)
    (q : KeyIndQuery S) (hq : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyIndFgPreImpl1Key useDh1 sIdx bIdx optU optV S P q =
      pqxdhKeyIndFgPreImpl useDh1 sIdx bIdx optU optV S P q := by
  cases q with | initPrin u => exact absurd rfl (hq u) | _ => rfl

/-! ## Case A (`DH1 = CDH(ik_U*, spk_V*)`) -/

@[expose] def FgSimInvDh1_1Key (S : Setup) (b : QueryBudget) (P : Primitives) (R : FgSlotReps P)
    (uIdx bIdx : ℕ) (uSk vSk : Bytes) (rem : ℕ)
    (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S) : Prop :=
  ∃ stGhost : FgKeyIndSimState S,
    st.sim = clearTargetSecIKAsign uIdx stGhost ∧
    FgSimInvDh1 S b P R uIdx bIdx uSk vSk rem hst stGhost ∧
    2 * min S.N_spk_tot S.N_recv ≤ (bundleSignedMessages uIdx hst.base.spkBundles).length + 2 * st.sigBudget ∧
    (∀ kv ∈ hst.base.principals, kv.2.secIKAsign = kv.2.secIKA0)

theorem fgSimInvDh1_1Key_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (R : FgSlotReps P) (uIdx bIdx : ℕ) (uSk vSk : Bytes) (secb : Bool) :
    FgSimInvDh1_1Key S b P R uIdx bIdx uSk vSk b.q_total
      (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeySimState.empty S secb) :=
  ⟨_root_.SignalPqxdh.Security.FgGapDh.FgKeyIndSimState.empty S secb, rfl,
    fgSimInvDh1_empty S b P R uIdx bIdx uSk vSk secb,
    by simp [KeyIndFgCutoffState.empty, FgKeyInd1KeySimState.empty, bundleSignedMessages],
    fun _ h => False.elim (List.not_mem_nil h)⟩

theorem fgSimInvDh1_1Key_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (R : FgSlotReps P) (maxLen uIdx bIdx : ℕ)
    (uSk vSk : Bytes) (a : Bool) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDead : deadDh1Full uIdx bIdx hst = false)
    (hInv : FgSimInvDh1_1Key S b P R uIdx bIdx uSk vSk rem hst st) :
    𝒟[(pure (badKeyIndFgDh1At P maxLen uIdx bIdx hst.base hst.advRoLog) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (pureExtractCdhFromSimState S P P.isValidDhTriple true b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) st.sim) ==
        P.pow8 (P.x25519 uSk (P.x25519Base vSk))) : ProbComp Bool)] {true} := by
  rcases hInv with ⟨stGhost, hSimEq, hGhostInv, _, _⟩
  rw [show pureExtractCdhFromSimState S P P.isValidDhTriple true b.q_total
      (P.x25519Base uSk) (P.x25519Base vSk) st.sim =
      pureExtractCdhFromSimState S P P.isValidDhTriple true b.q_total
        (P.x25519Base uSk) (P.x25519Base vSk) stGhost by rw [hSimEq]; rfl]
  exact fgSimInvDh1_terminal_le S b P hP R maxLen uIdx bIdx uSk vSk a rem hst stGhost hDead hGhostInv

theorem fgStepCoupling_dh1_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (uIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDeadFull : deadDh1Full uIdx bIdx hst = false)
    (hInv : FgSimInvDh1_1Key S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) uIdx bIdx uSk vSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeySimState S → ProbComp Bool)
    (hContFull : ∀ r hst' st', deadDh1Full uIdx bIdx hst' = false →
      FgSimInvDh1_1Key S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) uIdx bIdx uSk vSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadContFull : ∀ r hst', deadDh1Full uIdx bIdx hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1Key true uIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeySimImpl P uSk P.isValidDhTriple true uIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} :=
  fgStepCoupling_1Key_tgtPrin (b := b) true uIdx uIdx bIdx uSk huSk (some uSk) (some vSk) (P.x25519Base uSk) (P.x25519Base vSk)
    (pqxdhKeyIndFgPreImpl1Key true uIdx bIdx (some uSk) (some vSk) S P)
    (fgKeyInd1KeySimImpl P uSk P.isValidDhTriple true uIdx bIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
    (fgKeyIndSimImpl P P.isValidDhTriple true uIdx bIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
    (deadDh1Full uIdx bIdx)
    (FgSimInvDh1 S b P (FgSlotReps.ofDh1 P hP uSk vSk huSk hvSk) uIdx bIdx uSk vSk)
    q rem hst st hDeadFull hInv k1 k2 hContFull hDeadContFull
    (fun hDel => pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin true uIdx bIdx (some uSk) (some vSk) P q
      fun u h => by subst h; cases hDel)
    (fun hDel => by
      cases q with
      | initPrin _ => cases hDel
      | genSPK u j =>
        have hNe : (u.val == uIdx) = false := by simpa [isDelegatedQuery1Key] using hDel
        unfold fgKeyInd1KeySimImpl fgKeyInd1KeyStepPure fgGenSPK1KeyPure; simp [hNe]
      | _ => unfold fgKeyInd1KeySimImpl fgKeyInd1KeyStepPure; rfl)
    (fun _ _ => by simp only [fgKeyIndSimImpl, StateT_run_mk, simulateQ_gapDhFullImpl_fgKeyIndStep])
    (fun _ h => by cases h; exact ⟨hvSk, rfl⟩) (fun h => nomatch h)
    (fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
      ⟨⟨h1, h2, h3, by bound_solve, by bound_solve, h6, h7, h8, h9, h10, h11⟩, h6.2.1,
       fun kv hkv => (h8 kv hkv).2.2,
       fun uVal => by rw [h1]; exact any_idx_erasePrincipalsFg uIdx uVal _,
       fun uVal => by
         rw [h1]; dsimp only [eraseStateFg]; simp only [↓reduceIte]
         exact find?_idx_erasePrincipalsFg uIdx uVal _,
       fun k => by rw [h1]; exact any_idx_eraseSpkBundlesFg S bIdx k _⟩)
    (fun _ u sk ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hAny hLen hTgtSk =>
      ⟨by
        rcases Bool.or_eq_false_iff.mp hDeadFull with ⟨hD, hR⟩
        refine Bool.or_eq_false_iff.mpr
          ⟨?_, (spkTargetRevealed_eq_of_spkBundles_eq bIdx (hst1 := hst) rfl).trans hR⟩
        unfold deadDh1 at hD ⊢; dsimp only [List.find?]
        by_cases hT : (u.val == uIdx) = true <;> simp [hT, hD],
       ⟨by rw [h1]; dsimp only [eraseStateFg, erasePrincipalsFg, erasePrincipalEntryFg, List.map]
           by_cases hT : (u.val == uIdx) = true <;> simp [hT],
        h2, h3, by dsimp; bound_solve, by dsimp; bound_solve,
        ⟨(validPrincipals_cons S u _ hst.base.principals h6.1 hAny).1, h6.2.1, h6.2.2.1, h6.2.2.2⟩,
        h7, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hLen, rfl, hTgtSk⟩) (h8 kv),
        h9, h10, h11⟩⟩)
    (fun _ u u0 entry _ hTgt hF =>
      Bool.or_eq_true_iff.mpr (Or.inl (deadDh1_map_corrupted_eq_true_of_eq uIdx u.val hTgt hst u0 entry hF)))
    (fun _ u j _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hAny hLen hEqV _ =>
      ⟨by rw [h1]; dsimp only [eraseStateFg, eraseSpkBundlesFg, eraseSpkBundleEntryFg, List.map]
          have hFl : FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) = FgGapDh.spkBundleFlatIdx S u j := rfl
          by_cases hB : FgGapDh.spkBundleFlatIdx S u j = bIdx <;> simp [hFl, hB],
       h2, h3, by dsimp; bound_solve, by dsimp; bound_solve,
       ⟨h6.1, (validSpkBundles_cons S u j _ hst.base.spkBundles h6.2.1 hAny).1, h6.2.2.1, h6.2.2.2⟩,
       by unfold spkTargetIsV at h7 ⊢
          have hFl : FgGapDh.spkBundleFlatIdxVal S (u.val, j.val) = FgGapDh.spkBundleFlatIdx S u j := rfl
          by_cases hB : (FgGapDh.spkBundleFlatIdx S u j == bIdx) = true <;>
            simp [List.all_cons, h7, hFl, hB, hEqV vSk rfl],
       h8, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hLen, rfl, hEqV vSk rfl⟩) (h9 kv),
       h10, h11⟩)
    (fun hDel stG hG k1' k2' hC hD => by
      rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin true uIdx bIdx (some uSk) (some vSk) P q
        fun u h => by subst h; cases hDel]
      exact fgStepCoupling_dh1 S b P hP uIdx bIdx uSk vSk huSk hvSk q rem hst stG hDeadFull hG k1' k2' hC hD)

theorem prob_badKeyIndFgDh1At_1Key_le_gapDhWithSign (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (uIdx : ℕ) (_huIdx : uIdx ∈ Finset.range S.N_id) (bIdx : ℕ) (_hbIdx : bIdx ∈ Finset.range S.N_spk_tot) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh1At P b.q_ro uIdx bIdx x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAt true uIdx bIdx S b A) :=
  prob_badKeyIndFg_1Key_le_core (fgKeyInd1KeyGapDhAdvAt true uIdx bIdx S b A)
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1Key true uIdx bIdx (some uSk) (some vSk) S P)
    (fgKeyInd1KeyStep true uIdx bIdx S b.q_total)
    (fun u => fgKeyInd1KeyStepPure P u P.isValidDhTriple true uIdx bIdx S b.q_total)
    (fun U V st => extractCdhFromSimState S true b.q_total U V st.sim)
    (fun U V st => pureExtractCdhFromSimState S P P.isValidDhTriple true b.q_total U V st.sim)
    (fun hst => badKeyIndFgDh1At P b.q_ro uIdx bIdx hst.base hst.advRoLog) (fun _ _ => deadDh1Full uIdx bIdx)
    (fun uSk vSk hu hv => FgSimInvDh1_1Key S b P (FgSlotReps.ofDh1 P hP uSk vSk hu hv) uIdx bIdx uSk vSk)
    (fun u => simulateQ_gapDhWithSignFullImpl_fgKeyInd1KeyStep P u P.isValidDhTriple true uIdx bIdx S b.q_total)
    (fun U V st => simulateQ_gapDhFullImpl_extractCdhFromSimState S P P.isValidDhTriple true b.q_total U V st.sim)
    (evalDist_runKeyIndFgSim1Key_eq_preSample_gen P A.1
      (fun x => pure (badKeyIndFgDh1At P b.q_ro uIdx bIdx x.2.2.base x.2.2.advRoLog))
      (fun uSk vSk => pqxdhKeyIndFgPreImpl1Key true uIdx bIdx (some uSk) (some vSk) S P)
      (fun uSk => pqxdhKeyIndFgPreImpl1Key true uIdx bIdx (some uSk) none S P)
      (fun _ uSk => evalDist_preSample_V_1Key true uIdx bIdx (some uSk) P A.1.run _ _)
      (fun _ => by
        dsimp only
        rw [evalDist_preSample_initPrin_1Key uIdx P (fun opt => pqxdhKeyIndFgPreImpl1Key true uIdx bIdx opt none S P)
          (fun _ _ => rfl) (fun q hq _ => by cases q with | initPrin u => exact absurd rfl (hq u) | _ => rfl)
          (fun q s _ hx hF => (pqxdhKeyIndFgPreImpl1Key_preserves_hasFired true uIdx bIdx none none P q s hx).2.1 uIdx hF)
          A.1.run _ _, pqxdhKeyIndFgPreImpl1Key_none_none_eq]))
    (fun uSk vSk _ _ q hst hDead => by
      cases q with
      | initPrin u =>
        intro x hx
        refine mem_support_fgPreInitPrin1Key_elim true uIdx (some uSk) P u hst x hx
          (fun hB => by
            unfold deadDh1Full at hDead ⊢
            rw [deadDh1_eq_of_principals uIdx (hst1 := hst) (hst2 := x.2) (by rw [hB]),
              spkTargetRevealed_eq_of_spkBundles_eq bIdx (hst1 := hst) (hst2 := x.2) (by rw [hB])]
            exact hDead)
          (fun hAny _ _ hB => by
            unfold deadDh1Full at hDead ⊢
            rcases Bool.or_eq_true_iff.mp hDead with hD | hR
            · refine Bool.or_eq_true_iff.mpr (Or.inl ?_); unfold deadDh1 at hD ⊢
              cases hFP : hst.base.principals.find? (fun (u0, _) => u0 == uIdx) with
              | none => simp [hFP] at hD
              | some p0 =>
                rcases p0 with ⟨u0, e0⟩; simp only [hFP] at hD
                have hu0 : u0 = uIdx := beq_iff_eq.mp (List.find?_some (p := fun x : Nat × PrincipalEntry => x.1 == uIdx) hFP)
                have hNe : (u.val == uIdx) = false := by
                  cases hEqB : (u.val == uIdx)
                  · rfl
                  · have hT := List.any_eq_true (p := fun x : Nat × PrincipalEntry => x.1 == u.val) |>.mpr
                      ⟨(u0, e0), List.mem_of_find?_eq_some hFP, by simp [hu0, beq_iff_eq.mp hEqB]⟩
                    rw [hAny] at hT; cases hT
                rw [hB]; dsimp only [List.find?]; rw [hNe, hFP]; exact hD
            · exact Bool.or_eq_true_iff.mpr (Or.inr
                ((spkTargetRevealed_eq_of_spkBundles_eq bIdx (hst1 := hst) (hst2 := x.2) (by rw [hB])).trans hR)))
      | _ => exact pqxdhKeyIndFgPreImpl_preserves_deadDh1Full P uIdx bIdx uSk vSk _ hst hDead)
    (fun uSk vSk hu hv => fgStepCoupling_dh1_1Key S b P hP uIdx bIdx uSk vSk hu hv)
    (fun _ _ _ _ => badKeyIndFgDh1At_eq_false_of_deadDh1Full P b.q_ro uIdx bIdx)
    (fun uSk vSk hu hv => fgSimInvDh1_1Key_terminal_le S b P hP (FgSlotReps.ofDh1 P hP uSk vSk hu hv) b.q_ro uIdx bIdx uSk vSk)
    (fun uSk vSk hu hv => fgSimInvDh1_1Key_empty S b P (FgSlotReps.ofDh1 P hP uSk vSk hu hv) uIdx bIdx uSk vSk)

/-! ## Case B (`DH2 = CDH(ek_U*, ik_V*)`) -/

theorem pqxdhKeyIndFgPreImpl1KeyIk_eq_of_ne_initPrin {S : Setup}
    (sIdx kIdx : ℕ) (ikSk ekSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hq : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyIndFgPreImpl1KeyIk sIdx kIdx (some ikSk) (some ekSk) S P q =
      pqxdhKeyIndFgPreImplIk sIdx kIdx (some ekSk) (some ikSk) S P q := by
  cases q with | initPrin u => exact absurd rfl (hq u) | _ => rfl

theorem pqxdhKeyIndFgPreImpl1KeyIk_eq_fgPreImpl_of_ne_initPrin {S : Setup}
    (sIdx kIdx : ℕ) (ikSk ekSk : Bytes) (P : Primitives) (q : KeyIndQuery S) (hq : ∀ u, q ≠ .initPrin u) :
    pqxdhKeyIndFgPreImplIk sIdx kIdx (some ekSk) (some ikSk) S P q =
      pqxdhKeyIndFgPreImpl false sIdx (FgGapDh.Ik.noSpkIdx S) (some ekSk) none S P q := by
  cases q with | initPrin u => exact absurd rfl (hq u) | _ => rfl

@[expose] def FgSimInvDh2_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx kIdx : ℕ)
    (ikSk ekSk : Bytes) (hikSk : ikSk.length = 32) (hekSk : ekSk.length = 32)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S) : Prop :=
  ∃ stGhost : FgKeyIndSimState S,
    st.sim = clearTargetSecIKAsign kIdx stGhost ∧
    FgSimInvDh2 S b P hP sIdx kIdx ekSk ikSk hekSk hikSk rem hst stGhost ∧
    2 * min S.N_spk_tot S.N_recv ≤ (bundleSignedMessages kIdx hst.base.spkBundles).length + 2 * st.sigBudget ∧
    (∀ kv ∈ hst.base.principals, kv.2.secIKAsign = kv.2.secIKA0)

theorem fgSimInvDh2_1Key_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx kIdx : ℕ)
    (ikSk ekSk : Bytes) (hikSk : ikSk.length = 32) (hekSk : ekSk.length = 32) (secb : Bool) :
    FgSimInvDh2_1Key S b P hP sIdx kIdx ikSk ekSk hikSk hekSk b.q_total
      (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeySimState.empty S secb) :=
  ⟨_root_.SignalPqxdh.Security.FgGapDh.FgKeyIndSimState.empty S secb, rfl,
    fgSimInvDh2_empty S b P hP sIdx kIdx ekSk ikSk hekSk hikSk secb,
    by simp [KeyIndFgCutoffState.empty, FgKeyInd1KeySimState.empty, bundleSignedMessages],
    fun _ h => False.elim (List.not_mem_nil h)⟩

theorem fgSimInvDh2_1Key_terminal_le (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (maxLen sIdx kIdx : ℕ)
    (ikSk ekSk : Bytes) (hikSk : ikSk.length = 32) (hekSk : ekSk.length = 32)
    (a : Bool) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDead : deadDh2 P sIdx kIdx (P.x25519Base ikSk) hst = false)
    (hInv : FgSimInvDh2_1Key S b P hP sIdx kIdx ikSk ekSk hikSk hekSk rem hst st) :
    𝒟[(pure (badKeyIndFgDh2At P maxLen sIdx kIdx hst.base hst.advRoLog) : ProbComp Bool)] {true} ≤
      𝒟[(pure (P.pow8 (pureExtractCdh2FromAdvRoLog P.isValidDhTriple b.q_total
          (P.x25519Base ekSk) (P.x25519Base ikSk) st.sim.advRoLog) ==
        P.pow8 (P.x25519 ikSk (P.x25519Base ekSk))) : ProbComp Bool)] {true} := by
  rcases hInv with ⟨stGhost, hSimEq, hGhostInv, _, _⟩
  rw [show st.sim.advRoLog = stGhost.advRoLog by rw [hSimEq]; rfl, hP.pow8_x25519_comm ikSk ekSk]
  exact fgSimInvDh2_terminal_le S b P hP maxLen sIdx kIdx ekSk ikSk hekSk hikSk a rem hst stGhost hDead hGhostInv

theorem fgStepCoupling_dh2_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx kIdx : ℕ)
    (ikSk ekSk : Bytes) (hikSk : ikSk.length = 32) (hekSk : ekSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDead : deadDh2 P sIdx kIdx (P.x25519Base ikSk) hst = false)
    (hInv : FgSimInvDh2_1Key S b P hP sIdx kIdx ikSk ekSk hikSk hekSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeySimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadDh2 P sIdx kIdx (P.x25519Base ikSk) hst' = false →
      FgSimInvDh2_1Key S b P hP sIdx kIdx ikSk ekSk hikSk hekSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadDh2 P sIdx kIdx (P.x25519Base ikSk) hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyIk sIdx kIdx (some ikSk) (some ekSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeySimImplIk P ikSk P.isValidDhTriple sIdx kIdx S b.q_total
          (P.x25519Base ikSk) (P.x25519Base ekSk) q).run st >>= k2] {true} :=
  fgStepCoupling_1Key_tgtPrin (b := b) false sIdx kIdx (FgGapDh.Ik.noSpkIdx S) ikSk hikSk (some ekSk) none (P.x25519Base ekSk) (P.x25519Base ikSk)
    (pqxdhKeyIndFgPreImpl1KeyIk sIdx kIdx (some ikSk) (some ekSk) S P)
    (fgKeyInd1KeySimImplIk P ikSk P.isValidDhTriple sIdx kIdx S b.q_total (P.x25519Base ikSk) (P.x25519Base ekSk))
    (fgKeyIndSimImplIk P P.isValidDhTriple sIdx kIdx S b.q_total (P.x25519Base ekSk) (P.x25519Base ikSk))
    (deadDh2 P sIdx kIdx (P.x25519Base ikSk))
    (FgSimInvDh2 S b P hP sIdx kIdx ekSk ikSk hekSk hikSk)
    q rem hst st hDead hInv k1 k2 hCont hDeadCont
    (fun hDel => by
      have hNe : ∀ u, q ≠ .initPrin u := fun u h => by subst h; cases hDel
      rw [pqxdhKeyIndFgPreImpl1KeyIk_eq_of_ne_initPrin sIdx kIdx ikSk ekSk P q hNe,
        pqxdhKeyIndFgPreImpl1KeyIk_eq_fgPreImpl_of_ne_initPrin sIdx kIdx ikSk ekSk P q hNe])
    (fun hDel => by
      cases q with
      | initPrin _ => cases hDel
      | genSPK u j =>
        have hNe : (u.val == kIdx) = false := by simpa [isDelegatedQuery1Key] using hDel
        unfold fgKeyInd1KeySimImplIk fgKeyInd1KeyStepPureIk fgGenSPK1KeyPure; simp [hNe]
      | _ => unfold fgKeyInd1KeySimImplIk fgKeyInd1KeyStepPureIk; rfl)
    (fun hDel _ => by rw [fgKeyIndSimImplIk_run]; cases q with | initPrin _ => cases hDel | _ => rfl)
    (fun _ h => nomatch h) (fun _ => FgGapDh.Ik.spkBundleFlatIdx_ne_noSpkIdx S)
    (fun _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ =>
      ⟨⟨h1, h2, h3, by bound_solve, by bound_solve, h6, h7, h8, h9, h10, h11⟩, h6.2.1,
       fun kv hkv => (h8 kv hkv).2.2,
       fun uVal => by rw [h1]; dsimp only [eraseStateFgIk]; exact any_idx_erasePrincipalsFg kIdx uVal _,
       fun uVal => by rw [h1]; dsimp only [eraseStateFgIk]; exact find?_idx_erasePrincipalsFg kIdx uVal _,
       fun _ => by rw [h1]; rfl⟩)
    (fun _ u sk ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hAny hLen hTgtSk =>
      ⟨by refine Eq.trans ?_ hDead
          exact deadDh2_prin_cons_eq P sIdx kIdx _ (hst1 := hst) u.val _ rfl rfl hAny
            fun hU => ⟨by dsimp; rw [hTgtSk hU], rfl⟩,
       ⟨by rw [h1]; dsimp only [eraseStateFgIk, erasePrincipalsFg, erasePrincipalEntryFg, List.map]
           by_cases hT : (u.val == kIdx) = true <;> simp [hT],
        h2, h3, by dsimp; bound_solve, by dsimp; bound_solve,
        ⟨(validPrincipals_cons S u _ hst.base.principals h6.1 hAny).1, h6.2.1, h6.2.2.1, h6.2.2.2⟩,
        by unfold prinTargetIsV at h7 ⊢
           by_cases hT : (u.val == kIdx) = true <;> simp [List.all_cons, h7, hT, hTgtSk],
        fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hLen, rfl, hTgtSk⟩) (h8 kv),
        h9, h10, h11⟩⟩)
    (fun _ u u0 entry hG hTgt hF =>
      deadDh2_map_corrupted_eq_true_of_eq P sIdx kIdx u.val _ hTgt hst hG.2.2.2.2.2.2.1 u0 entry hF)
    (fun _ u j _ _ _ _ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ hAny hLen _ _ =>
      ⟨by rw [h1]; simp [FgGapDh.Ik.spkBundleFlatIdx_ne_noSpkIdx S u j]; rfl,
       h2, h3, by dsimp; bound_solve, by dsimp; bound_solve,
       ⟨h6.1, (validSpkBundles_cons S u j _ hst.base.spkBundles h6.2.1 hAny).1, h6.2.2.1, h6.2.2.2⟩,
       h7, h8, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hLen, rfl⟩) (h9 kv), h10, h11⟩)
    (fun hDel stG hG k1' k2' hC hD => by
      rw [pqxdhKeyIndFgPreImpl1KeyIk_eq_of_ne_initPrin sIdx kIdx ikSk ekSk P q fun u h => by subst h; cases hDel]
      exact fgStepCoupling_dh2 S b P hP sIdx kIdx ekSk ikSk hekSk hikSk q rem hst stG hDead hG k1' k2' hC hD)

theorem prob_badKeyIndFgDh2At_1Key_le_gapDhWithSign (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (sIdx : ℕ) (hsIdx : sIdx ∈ Finset.range S.N_send_tot) (kIdx : ℕ) (_hkIdx : kIdx ∈ Finset.range S.N_id) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh2At P b.q_ro sIdx kIdx x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAtIk sIdx kIdx S b A) :=
  prob_badKeyIndFg_1Key_le_core (fgKeyInd1KeyGapDhAdvAtIk sIdx kIdx S b A)
    (fun ikSk ekSk => pqxdhKeyIndFgPreImpl1KeyIk sIdx kIdx (some ikSk) (some ekSk) S P)
    (fgKeyInd1KeyStepIk sIdx kIdx S b.q_total)
    (fun u => fgKeyInd1KeyStepPureIk P u P.isValidDhTriple sIdx kIdx S b.q_total)
    (fun U V st => extractCdh2FromAdvRoLog b.q_total V U st.sim.advRoLog)
    (fun U V st => pureExtractCdh2FromAdvRoLog P.isValidDhTriple b.q_total V U st.sim.advRoLog)
    (fun hst => badKeyIndFgDh2At P b.q_ro sIdx kIdx hst.base hst.advRoLog)
    (fun ikSk _ => deadDh2 P sIdx kIdx (P.x25519Base ikSk))
    (fun ikSk ekSk hik hek => FgSimInvDh2_1Key S b P hP sIdx kIdx ikSk ekSk hik hek)
    (fun u => simulateQ_gapDhWithSignFullImpl_fgKeyInd1KeyStepIk P u P.isValidDhTriple sIdx kIdx S b.q_total)
    (fun U V st => simulateQ_gapDhFullImpl_extractCdh2FromAdvRoLog P P.isValidDhTriple b.q_total V U st.sim.advRoLog)
    (by
      dsimp only; rw [OracleComp.evalDist_bind_bind_swap sampleScalar32 sampleScalar32 _]
      exact evalDist_runKeyIndFgSim1Key_eq_preSample_gen P A.1
        (fun x => pure (badKeyIndFgDh2At P b.q_ro sIdx kIdx x.2.2.base x.2.2.advRoLog))
        (fun ekSk ikSk => pqxdhKeyIndFgPreImpl1KeyIk sIdx kIdx (some ikSk) (some ekSk) S P)
        (fun ekSk => pqxdhKeyIndFgPreImpl1Key false sIdx (FgGapDh.Ik.noSpkIdx S) (some ekSk) none S P)
        (fun _ ekSk => by
          rw [← pqxdhKeyIndFgPreImpl1KeyIk_none_eq sIdx kIdx (some ekSk) P]
          exact evalDist_preSample_initPrin_1Key kIdx P (fun opt => pqxdhKeyIndFgPreImpl1KeyIk sIdx kIdx opt (some ekSk) S P)
            (fun _ _ => rfl) (fun q hq _ => by cases q with | initPrin u => exact absurd rfl (hq u) | _ => rfl)
            (fun q s x hx hF => by
              cases q
              case initPrin u => exact (fgPreInitPrin1Key_preserves true kIdx none P u s hx).2.1 kIdx hF
              all_goals exact (pqxdhKeyIndFgPreImpl_preserves_hasFired false sIdx (FgGapDh.Ik.noSpkIdx S) (some ekSk) none P _ s x hx).2.1 kIdx hF)
            A.1.run _ _)
        (fun _ => by
          dsimp only
          rw [evalDist_preSample_U_dh3_1Key sIdx (FgGapDh.Ik.noSpkIdx S) none P A.1.run _ _, pqxdhKeyIndFgPreImpl1Key_none_none_eq]))
    (fun ikSk ekSk _ _ q hst hDead => by
      cases q with
      | initPrin u =>
        intro x hx
        refine mem_support_fgPreInitPrin1Key_elim true kIdx (some ikSk) P u hst x hx
          (fun hB => by rw [deadDh2_eq_of_prin_sess P sIdx kIdx _ (hst1 := hst) (hst2 := x.2) (by rw [hB]) (by rw [hB])]; exact hDead)
          (fun hAny sk hSk hB => by
            rw [deadDh2_prin_cons_eq P sIdx kIdx (P.x25519Base ikSk) (hst1 := hst) (hst2 := x.2) u.val _ (by rw [hB]) (by rw [hB]) hAny fun hU => by
              simp only [hU, Bool.true_and, ↓reduceIte, support_pure, Set.mem_singleton_iff] at hSk; subst hSk; exact ⟨rfl, rfl⟩]
            exact hDead)
      | _ => exact pqxdhKeyIndFgPreImplIk_preserves_deadDh2 P sIdx kIdx (Finset.mem_range.mp hsIdx) ekSk ikSk _ hst hDead)
    (fun ikSk ekSk hik hek => fgStepCoupling_dh2_1Key S b P hP sIdx kIdx ikSk ekSk hik hek)
    (fun ikSk _ _ _ => badKeyIndFgDh2At_eq_false_of_deadDh2 P b.q_ro sIdx kIdx (P.x25519Base ikSk))
    (fun ikSk ekSk hik hek => fgSimInvDh2_1Key_terminal_le S b P hP b.q_ro sIdx kIdx ikSk ekSk hik hek)
    (fun ikSk ekSk hik hek => fgSimInvDh2_1Key_empty S b P hP sIdx kIdx ikSk ekSk hik hek)

/-! ## Cases C (`DH3 = CDH(ek_U*, spk_V*)`) and D (`DH4 = CDH(ek_U*, opk_V*)`) -/

private theorem deadDh3Full_eq_of_spk_sess {S : Setup} (P : Primitives) (sIdx bIdx : ℕ) (V : Bytes)
    {hst1 hst2 : KeyIndFgCutoffState S} (hSpk : hst2.base.spkBundles = hst1.base.spkBundles)
    (hSess : (hst2.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map KeyIndInitiatorEntry.peerSpkPk =
      (hst1.base.sessions.find? (fun s => initSessionSlotIdx s.sid == sIdx)).map KeyIndInitiatorEntry.peerSpkPk) :
    deadDh3Full P sIdx bIdx V hst2 = deadDh3Full P sIdx bIdx V hst1 := by
  unfold deadDh3Full
  rw [deadDh3_eq_of_spk_sess P sIdx bIdx V hSpk hSess, spkTargetRevealed_eq_of_spkBundles_eq bIdx hSpk]

private theorem initPrin1Key_preserves_of_unch {S : Setup} (tIdx : ℕ) (opt : Option Bytes) (P : Primitives)
    (Dead : KeyIndFgCutoffState S → Bool) (hst : KeyIndFgCutoffState S) (u : Fin S.N_id)
    (hUnch : ∀ hst' : KeyIndFgCutoffState S, hst'.base.spkBundles = hst.base.spkBundles →
      hst'.base.opkEntries = hst.base.opkEntries → hst'.base.sessions = hst.base.sessions → Dead hst' = Dead hst)
    (hDead : Dead hst = true) :
    ∀ x ∈ support ((liftFgBase (fgPreInitPrin1Key false tIdx opt S P u)).run hst), Dead x.2 = true := fun x hx =>
  mem_support_fgPreInitPrin1Key_elim false tIdx opt P u hst x hx
    (fun hB => by rw [hUnch x.2 (by rw [hB]) (by rw [hB]) (by rw [hB])]; exact hDead)
    (fun _ _ _ hB => by rw [hUnch x.2 (by rw [hB]) (by rw [hB]) (by rw [hB])]; exact hDead)

@[expose] def FgSimInvDh3_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S) : Prop :=
  FgSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst st.sim

theorem fgStepCoupling_dh3_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx bIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDeadFull : deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh3_1Key S b P hP sIdx bIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeySimState S → ProbComp Bool)
    (hContFull : ∀ r hst' st', deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst' = false →
      FgSimInvDh3_1Key S b P hP sIdx bIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadContFull : ∀ r hst', deadDh3Full P sIdx bIdx (P.x25519Base vSk) hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1Key false sIdx bIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeySimImpl P uSk P.isValidDhTriple false sIdx bIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact fgStepCoupling_1Key_nonTgt sIdx (some uSk) (P.x25519Base uSk)
    (pqxdhKeyIndFgPreImpl1Key false sIdx bIdx (some uSk) (some vSk) S P)
    (fgKeyInd1KeySimImpl P uSk P.isValidDhTriple false sIdx bIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
    (fgKeyIndSimImpl P P.isValidDhTriple false sIdx bIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
    (deadDh3Full P sIdx bIdx (P.x25519Base vSk)) (FgSimInvDh3 S b P hP sIdx bIdx uSk vSk huSk hvSk)
    q rem hst st hDeadFull k1 k2 hContFull (by rw [h1]; rfl)
    ⟨h1, h2, h3, by bound_solve, by bound_solve, h6, h7, h8, h9⟩
    (fun u sk hAny hLen =>
      ⟨by rw [deadDh3Full_eq_of_spk_sess P sIdx bIdx _ rfl rfl]; exact hDeadFull,
       ⟨by rw [h1]; rfl, h2, h3, by dsimp; bound_solve, by dsimp; bound_solve,
        ⟨(validPrincipals_cons S u _ hst.base.principals h6.1 hAny).1, h6.2⟩,
        h7, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hLen, rfl⟩) (h8 kv), h9⟩⟩)
    (fun hNe =>
      ⟨by cases q with
          | initPrin u => exact absurd rfl (hNe u)
          | genSPK _ _ => unfold fgKeyInd1KeySimImpl fgKeyInd1KeyStepPure fgGenSPK1KeyPure fgKeyIndSimImpl; simp
          | _ => unfold fgKeyInd1KeySimImpl fgKeyInd1KeyStepPure fgKeyIndSimImpl; simp,
       fun k2' hC => by
         rw [pqxdhKeyIndFgPreImpl1Key_eq_of_ne_initPrin false sIdx bIdx (some uSk) (some vSk) P q hNe]
         exact fgStepCoupling_dh3 S b P hP sIdx bIdx uSk vSk huSk hvSk q rem hst st.sim hDeadFull
           ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ k1 k2' hC hDeadContFull⟩)

theorem prob_badKeyIndFgDh3At_1Key_le_gapDhWithSign (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (sIdx : ℕ) (hsIdx : sIdx ∈ Finset.range S.N_send_tot) (bIdx : ℕ) (_hbIdx : bIdx ∈ Finset.range S.N_spk_tot) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh3At P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAt false sIdx bIdx S b A) :=
  prob_badKeyIndFg_1Key_le_core (fgKeyInd1KeyGapDhAdvAt false sIdx bIdx S b A)
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1Key false sIdx bIdx (some uSk) (some vSk) S P)
    (fgKeyInd1KeyStep false sIdx bIdx S b.q_total)
    (fun u => fgKeyInd1KeyStepPure P u P.isValidDhTriple false sIdx bIdx S b.q_total)
    (fun U V st => extractCdhFromSimState S false b.q_total U V st.sim)
    (fun U V st => pureExtractCdhFromSimState S P P.isValidDhTriple false b.q_total U V st.sim)
    (fun hst => badKeyIndFgDh3At P b.q_ro sIdx bIdx hst.base hst.advRoLog)
    (fun _ vSk => deadDh3Full P sIdx bIdx (P.x25519Base vSk))
    (fun uSk vSk hu hv => FgSimInvDh3_1Key S b P hP sIdx bIdx uSk vSk hu hv)
    (fun u => simulateQ_gapDhWithSignFullImpl_fgKeyInd1KeyStep P u P.isValidDhTriple false sIdx bIdx S b.q_total)
    (fun U V st => simulateQ_gapDhFullImpl_extractCdhFromSimState S P P.isValidDhTriple false b.q_total U V st.sim)
    (evalDist_runKeyIndFgSim1Key_eq_preSample_gen P A.1
      (fun x => pure (badKeyIndFgDh3At P b.q_ro sIdx bIdx x.2.2.base x.2.2.advRoLog))
      (fun uSk vSk => pqxdhKeyIndFgPreImpl1Key false sIdx bIdx (some uSk) (some vSk) S P)
      (fun uSk => pqxdhKeyIndFgPreImpl1Key false sIdx bIdx (some uSk) none S P)
      (fun _ uSk => evalDist_preSample_V_1Key false sIdx bIdx (some uSk) P A.1.run _ _)
      (fun _ => by
        dsimp only
        rw [evalDist_preSample_U_dh3_1Key sIdx bIdx none P A.1.run _ _, pqxdhKeyIndFgPreImpl1Key_none_none_eq]))
    (fun uSk vSk _ _ q hst hDead => by
      cases q with
      | initPrin u =>
        exact initPrin1Key_preserves_of_unch sIdx (some uSk) P (deadDh3Full P sIdx bIdx (P.x25519Base vSk)) hst u
          (fun _ hS _ hSe => deadDh3Full_eq_of_spk_sess P sIdx bIdx _ hS (by rw [hSe])) hDead
      | _ => exact pqxdhKeyIndFgPreImpl_preserves_deadDh3Full P sIdx bIdx (Finset.mem_range.mp hsIdx) uSk vSk _ hst hDead)
    (fun uSk vSk hu hv => fgStepCoupling_dh3_1Key S b P hP sIdx bIdx uSk vSk hu hv)
    (fun _ vSk _ _ => badKeyIndFgDh3At_eq_false_of_deadDh3Full P b.q_ro sIdx bIdx (P.x25519Base vSk))
    (fun uSk vSk hu hv a rem s1 s2 =>
      fgSimInvDh3_terminal_le S b P hP b.q_ro sIdx bIdx uSk vSk hu hv a rem s1 s2.sim)
    (fun uSk vSk hu hv => fgSimInvDh3_empty S b P hP sIdx bIdx uSk vSk hu hv)

theorem pqxdhKeyIndFgPreImpl1KeyOpk_preserves_deadDh4 {S : Setup} (P : Primitives)
    (sIdx oIdx : ℕ) (hsIdx : sIdx < S.N_send_tot) (uSk vSk : Bytes)
    (q : KeyIndQuery S) (hst : KeyIndFgCutoffState S)
    (hDead : deadDh4 P sIdx oIdx (P.x25519Base vSk) hst = true) :
    ∀ x ∈ support ((pqxdhKeyIndFgPreImpl1KeyOpk sIdx oIdx (some uSk) (some vSk) S P q).run hst),
      deadDh4 P sIdx oIdx (P.x25519Base vSk) x.2 = true := by
  cases q with
  | initPrin u =>
    exact initPrin1Key_preserves_of_unch S.N_id none P (deadDh4 P sIdx oIdx (P.x25519Base vSk)) hst u
      (fun _ _ hO hSe => deadDh4_eq_of_opk_sess P sIdx oIdx _ hO (by rw [hSe])) hDead
  | _ => exact pqxdhKeyIndFgPreImplOpk_preserves_deadDh4 P sIdx oIdx hsIdx uSk vSk _ hst hDead

@[expose] def FgSimInvDh4_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx oIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S) : Prop :=
  FgSimInvDh4 S b P hP sIdx oIdx uSk vSk huSk hvSk rem hst st.sim

theorem fgSimInvDh4_1Key_empty (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx oIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32) (secb : Bool) :
    FgSimInvDh4_1Key S b P hP sIdx oIdx uSk vSk huSk hvSk b.q_total
      (KeyIndFgCutoffState.empty S secb) (FgKeyInd1KeySimState.empty S secb) :=
  fgSimInvDh4_empty S b P hP sIdx oIdx uSk vSk huSk hvSk secb

theorem fgStepCoupling_dh4_1Key (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (sIdx oIdx : ℕ)
    (uSk vSk : Bytes) (huSk : uSk.length = 32) (hvSk : vSk.length = 32)
    (q : KeyIndQuery S) (rem : ℕ) (hst : KeyIndFgCutoffState S) (st : FgKeyInd1KeySimState S)
    (hDead : deadDh4 P sIdx oIdx (P.x25519Base vSk) hst = false)
    (hInv : FgSimInvDh4_1Key S b P hP sIdx oIdx uSk vSk huSk hvSk (rem + 1) hst st)
    (k1 : KeyIndResponse × KeyIndFgCutoffState S → ProbComp Bool)
    (k2 : KeyIndResponse × FgKeyInd1KeySimState S → ProbComp Bool)
    (hCont : ∀ r hst' st', deadDh4 P sIdx oIdx (P.x25519Base vSk) hst' = false →
      FgSimInvDh4_1Key S b P hP sIdx oIdx uSk vSk huSk hvSk rem hst' st' →
      𝒟[k1 (r, hst')] {true} ≤ 𝒟[k2 (r, st')] {true})
    (hDeadCont : ∀ r hst', deadDh4 P sIdx oIdx (P.x25519Base vSk) hst' = true → 𝒟[k1 (r, hst')] {true} = 0) :
    𝒟[(pqxdhKeyIndFgPreImpl1KeyOpk sIdx oIdx (some uSk) (some vSk) S P q).run hst >>= k1] {true} ≤
      𝒟[(fgKeyInd1KeySimImplOpk P uSk P.isValidDhTriple sIdx oIdx S b.q_total
          (P.x25519Base uSk) (P.x25519Base vSk) q).run st >>= k2] {true} := by
  rcases hInv with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  exact fgStepCoupling_1Key_nonTgt S.N_id none (P.x25519Base uSk)
    (pqxdhKeyIndFgPreImpl1KeyOpk sIdx oIdx (some uSk) (some vSk) S P)
    (fgKeyInd1KeySimImplOpk P uSk P.isValidDhTriple sIdx oIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
    (fgKeyIndSimImplOpk P P.isValidDhTriple sIdx oIdx S b.q_total (P.x25519Base uSk) (P.x25519Base vSk))
    (deadDh4 P sIdx oIdx (P.x25519Base vSk)) (FgSimInvDh4 S b P hP sIdx oIdx uSk vSk huSk hvSk)
    q rem hst st hDead k1 k2 hCont (by rw [h1]; rfl)
    ⟨h1, h2, h3, by bound_solve, by bound_solve, h6, h7, h8, h9⟩
    (fun u sk hAny hLen =>
      ⟨by rw [deadDh4_eq_of_opk_sess P sIdx oIdx _ rfl rfl]; exact hDead,
       ⟨by rw [h1]; rfl, h2, h3, by dsimp; bound_solve, by dsimp; bound_solve,
        ⟨(validPrincipals_cons S u _ hst.base.principals h6.1 hAny).1, h6.2⟩,
        h7, fun kv hkv => (List.mem_cons.mp hkv).elim (fun h => h ▸ ⟨hLen, rfl⟩) (h8 kv), h9⟩⟩)
    (fun hNe =>
      ⟨by cases q with
          | initPrin u => exact absurd rfl (hNe u)
          | genSPK _ _ =>
            rw [fgKeyIndSimImplOpk_run]
            unfold fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk fgGenSPK1KeyPure fgKeyIndStepPureOpk; simp
          | _ => rw [fgKeyIndSimImplOpk_run]; unfold fgKeyInd1KeySimImplOpk fgKeyInd1KeyStepPureOpk; simp,
       fun k2' hC => by
         have hPreEq : pqxdhKeyIndFgPreImpl1KeyOpk sIdx oIdx (some uSk) (some vSk) S P q =
             pqxdhKeyIndFgPreImplOpk sIdx oIdx (some uSk) (some vSk) S P q := by
           cases q with | initPrin u => exact absurd rfl (hNe u) | _ => rfl
         rw [hPreEq]
         exact fgStepCoupling_dh4 S b P hP sIdx oIdx uSk vSk huSk hvSk q rem hst st.sim hDead
           ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ k1 k2' hC hDeadCont⟩)

theorem prob_badKeyIndFgDh4At_1Key_le_gapDhWithSign (S : Setup) (b : QueryBudget) (P : Primitives)
    (hP : CryptoWellFormedPrimitivesδ P) (A : BoundedAdv (KeyIndAdversary S) b)
    (sIdx : ℕ) (hsIdx : sIdx ∈ Finset.range S.N_send_tot) (oIdx : ℕ) (_hoIdx : oIdx ∈ Finset.range S.N_opk_tot) :
    (𝒟[runKeyIndFgSim1Key S P A.1 >>= fun x =>
        pure (badKeyIndFgDh4At P b.q_ro sIdx oIdx x.2.2.base x.2.2.advRoLog)] {true}).toReal ≤
      GapDhWithSignReal P P.isValidDhTriple P.pow8 (fgKeyInd1KeyGapDhAdvAtOpk sIdx oIdx S b A) :=
  prob_badKeyIndFg_1Key_le_core (fgKeyInd1KeyGapDhAdvAtOpk sIdx oIdx S b A)
    (fun uSk vSk => pqxdhKeyIndFgPreImpl1KeyOpk sIdx oIdx (some uSk) (some vSk) S P)
    (fgKeyInd1KeyStepOpk sIdx oIdx S b.q_total)
    (fun u => fgKeyInd1KeyStepPureOpk P u P.isValidDhTriple sIdx oIdx S b.q_total)
    (fun U V st => extractCdh4FromAdvRoLog b.q_total U V st.sim.advRoLog)
    (fun U V st => pureExtractCdh4FromAdvRoLog P.isValidDhTriple b.q_total U V st.sim.advRoLog)
    (fun hst => badKeyIndFgDh4At P b.q_ro sIdx oIdx hst.base hst.advRoLog)
    (fun _ vSk => deadDh4 P sIdx oIdx (P.x25519Base vSk))
    (fun uSk vSk hu hv => FgSimInvDh4_1Key S b P hP sIdx oIdx uSk vSk hu hv)
    (fun u => simulateQ_gapDhWithSignFullImpl_fgKeyInd1KeyStepOpk P u P.isValidDhTriple sIdx oIdx S b.q_total)
    (fun U V st => simulateQ_gapDhFullImpl_extractCdh4FromAdvRoLog P P.isValidDhTriple b.q_total U V st.sim.advRoLog)
    (evalDist_runKeyIndFgSim1Key_eq_preSample_gen P A.1
      (fun x => pure (badKeyIndFgDh4At P b.q_ro sIdx oIdx x.2.2.base x.2.2.advRoLog))
      (fun uSk vSk => pqxdhKeyIndFgPreImpl1KeyOpk sIdx oIdx (some uSk) (some vSk) S P)
      (fun uSk => pqxdhKeyIndFgPreImpl1Key false sIdx (FgGapDh.Opk.noSpkIdx S) (some uSk) none S P)
      (fun _ uSk => by
        rw [← pqxdhKeyIndFgPreImpl1KeyOpk_none_eq sIdx oIdx (some uSk) P]
        exact evalDist_preSample_V_opk_1Key sIdx oIdx (some uSk) P A.1.run _ _)
      (fun _ => by
        dsimp only
        rw [evalDist_preSample_U_dh3_1Key sIdx (FgGapDh.Opk.noSpkIdx S) none P A.1.run _ _, pqxdhKeyIndFgPreImpl1Key_none_none_eq]))
    (fun uSk vSk _ _ => pqxdhKeyIndFgPreImpl1KeyOpk_preserves_deadDh4 P sIdx oIdx (Finset.mem_range.mp hsIdx) uSk vSk)
    (fun uSk vSk hu hv => fgStepCoupling_dh4_1Key S b P hP sIdx oIdx uSk vSk hu hv)
    (fun _ vSk _ _ => badKeyIndFgDh4At_eq_false_of_deadDh4 P b.q_ro sIdx oIdx (P.x25519Base vSk))
    (fun uSk vSk hu hv a rem s1 s2 hDF hInv => fgSimInvDh4_terminal_le S b P hP b.q_ro sIdx oIdx uSk vSk hu hv a rem s1 s2.sim hDF hInv)
    (fun uSk vSk hu hv => fgSimInvDh4_1Key_empty S b P hP sIdx oIdx uSk vSk hu hv)

end Proofs.SignalPqxdh.Security.FgGapDh1Key
