/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase  -- proof-setup: allow-public-import spqrSiteD1600, pureCw1600, and OuterDFSimBridge.liftSessReC/liftSessReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK appears in exported theorems
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import sessGateHooks and sessCw appear in exported theorems
import Computational.Proofs.ReductionDsl.CostAlg.IoWork
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Form1.ByteRange

/-!
# Shape-Exact `SessOK` Walker & `liftSessReC` Algebra (`Session/OuterDFSimDFSOKLift`, `SESS-ODF-2`)

**Not trusted.** Provides the generic shape-exact `aComp` + `cWork` → `SessOK` engine and the
`liftSessReC` / `liftSessReE` unfolding and renaming algebra for `OuterDFSimDFSOK*`:

1. **Shape-exact expression & computation work (`eWork`, `wExpr`, `cWork`, `wComp`) (`§1`)**:
   charges bounded loops by `min K rl.1.1` and `.query g e` at the call-site shape `(aExpr ...).1`;
   proves `eWork_le` and `sessOK_of_aComp`.
2. **Session specialization (`sessOpCw1600`, `sessExpr_ok`, `sessOK_ret_aExpr`) (`§2`)**.
3. **`liftSessReC` / `liftSessReE` unfolding & `renameM` commutation (`§3`)**:
   forwards `liftSessReC`/`liftSessReE`/`liftSessReC_bind` from `OuterDFSimBridge` and proves
   `qFree` unfolding + `liftSessReC_renameM` / `liftSessReE_renameM`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicSessionOps atomicSig foldML iterM
  liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift

open Computational.Proofs.ReductionDsl.CostAlg.IoWork (foldrAll)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_foldML_fits gsupp_iterM_fits)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW gsupp opFitsK
  wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat IfHooks OpHooks Sat Shp aComp
  aComp_sound aExpr aExpr_sound envSat_cons loopShp loop_family sat_mono)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.ByteRange (foldrAll_idx)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt noSamp
  noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKBase (pureCw1600 pureGateHooks
  sessPureOpWeight1600_le_of_gate spqrSiteD1600)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (dynX_bind_le sessCw sessGateHooks
  sessGateHooks_sound sessOpWeight_le_of_gate)

/-! ## §1. Generic Shape-Exact `eWork` / `cWork` & `sessOK_of_aComp` -/

section GenericShapeWork

variable {S : Sig} {O : Ops S}

private theorem loopX_le_len_mul {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ (xs.take K).length * c := by
  unfold loopX
  have h1 := List.sum_le_sum (f := f) (g := fun _ => c) (l := xs.take K) hf
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  omega

private theorem foldrX_le_of_foldrAll {α β : Type} (f : α → β → β) (g : α → β → ℕ) (c : ℕ) :
    ∀ (xs : List α) (z : β),
      foldrAll f (fun x acc => g x acc ≤ c) xs z → foldrX f g xs z ≤ xs.length * c
  | [], _, _ => Nat.zero_le _
  | x :: xs, z, ⟨hx, hxs⟩ => by
      have := foldrX_le_of_foldrAll f g c xs z hxs
      simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

/-- Shape-aware static upper bound on `exprWork`, charging bounded list loops by `min K rl.1.1`. -/
@[expose] def eWork (w : ℕ) (H : OpHooks O) (cw : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Expr O Γ t → ℕ
  | _, _, _, .var _ | _, _, _, .unit | _, _, _, .bool _
  | _, _, _, .nat _ | _, _, _, .none | _, _, _, .nil => 0
  | _, _, ε, .op o a => eWork w H cw ε a + cw o
  | _, _, ε, .mulK _ a | _, _, ε, .divK _ a | _, _, ε, .modK _ a
  | _, _, ε, .not a | _, _, ε, .fst a | _, _, ε, .snd a
  | _, _, ε, .inl a | _, _, ε, .inr a | _, _, ε, .some a
  | _, _, ε, .len a | _, _, ε, .tconst a => eWork w H cw ε a
  | _, _, ε, .add a b | _, _, ε, .sub a b | _, _, ε, .lt a b
  | _, _, ε, .eqN a b | _, _, ε, .and a b | _, _, ε, .pair a b
  | _, _, ε, .cons a b | _, _, ε, .take a b | _, _, ε, .appendL _ a b
  | _, _, ε, .tget a b => eWork w H cw ε a + eWork w H cw ε b
  | _, _, ε, .letE a b =>
      eWork w H cw ε a + eWork w H cw (.cons (aExpr w H ε a).1 ε) b
  | _, _, ε, .ite c a b =>
      eWork w H cw ε c + max (eWork w H cw ε a) (eWork w H cw ε b)
  | _, _, ε, .tset c a b =>
      eWork w H cw ε c + eWork w H cw ε a + eWork w H cw ε b
  | _, _, ε, .caseOpt (t := a) e n s =>
      let re := aExpr w H ε e
      eWork w H cw ε e + max (eWork w H cw ε n) (eWork w H cw (.cons (show Shp a from re.1) ε) s)
  | _, _, ε, .caseSum e l r =>
      let re := aExpr w H ε e
      eWork w H cw ε e + max (eWork w H cw (.cons re.1.1 ε) l) (eWork w H cw (.cons re.1.2 ε) r)
  | _, _, ε, .findB K l p | _, _, ε, .anyB K l p | _, _, ε, .mapB K l p =>
      let rl := aExpr w H ε l
      eWork w H cw ε l + min K rl.1.1 * eWork w H cw (.cons rl.1.2 ε) p
  | _, u, ε, .foldrB K l z fb =>
      let rl := aExpr w H ε l
      let rz := aExpr w H ε z
      let sh_top := loopShp u (fun s => aExpr w H (.cons rl.1.2 (.cons s ε)) fb) rz.1 (min K rl.1.1)
      eWork w H cw ε l + eWork w H cw ε z +
        min K rl.1.1 * eWork w H cw (.cons rl.1.2 (.cons sh_top ε)) fb

/-- Side obligation for `eWork` (trivial on `foldrB`-free expressions). -/
@[expose] def wExpr (w : ℕ) (H : OpHooks O) :
    {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Expr O Γ t → Prop
  | _, _, _, .var _ | _, _, _, .unit | _, _, _, .bool _
  | _, _, _, .nat _ | _, _, _, .none | _, _, _, .nil => True
  | _, _, ε, .op _ a | _, _, ε, .mulK _ a | _, _, ε, .divK _ a | _, _, ε, .modK _ a
  | _, _, ε, .not a | _, _, ε, .fst a | _, _, ε, .snd a
  | _, _, ε, .inl a | _, _, ε, .inr a | _, _, ε, .some a
  | _, _, ε, .len a | _, _, ε, .tconst a => wExpr w H ε a
  | _, _, ε, .add a b | _, _, ε, .sub a b | _, _, ε, .lt a b
  | _, _, ε, .eqN a b | _, _, ε, .and a b | _, _, ε, .pair a b
  | _, _, ε, .cons a b | _, _, ε, .take a b | _, _, ε, .appendL _ a b
  | _, _, ε, .tget a b => wExpr w H ε a ∧ wExpr w H ε b
  | _, _, ε, .letE a b => wExpr w H ε a ∧ wExpr w H (.cons (aExpr w H ε a).1 ε) b
  | _, _, ε, .ite c a b | _, _, ε, .tset c a b =>
      wExpr w H ε c ∧ wExpr w H ε a ∧ wExpr w H ε b
  | _, _, ε, .caseOpt (t := a) e n s =>
      wExpr w H ε e ∧ wExpr w H ε n ∧ wExpr w H (.cons (show Shp a from (aExpr w H ε e).1) ε) s
  | _, _, ε, .caseSum e l r =>
      let re := aExpr w H ε e
      wExpr w H ε e ∧ wExpr w H (.cons re.1.1 ε) l ∧ wExpr w H (.cons re.1.2 ε) r
  | _, _, ε, .findB _ l p | _, _, ε, .anyB _ l p | _, _, ε, .mapB _ l p =>
      wExpr w H ε l ∧ wExpr w H (.cons (aExpr w H ε l).1.2 ε) p
  | _, u, ε, .foldrB K l z fb =>
      let rl := aExpr w H ε l
      let rz := aExpr w H ε z
      let sh_top := loopShp u (fun s => aExpr w H (.cons rl.1.2 (.cons s ε)) fb) rz.1 (min K rl.1.1)
      wExpr w H ε l ∧ wExpr w H ε z ∧ (aExpr w H (.cons rl.1.2 (.cons sh_top ε)) fb).2 ∧
        wExpr w H (.cons rl.1.2 (.cons sh_top ε)) fb

theorem eWork_le (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O)
    (hH : H.Sound enc) (wf : (o : O.Op) → (O.dom o).denote → ℕ) (cw : O.Op → ℕ)
    (hop : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → wf o x ≤ cw o) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → (aExpr w H ε e).2 → wExpr w H ε e →
        exprWork wf e ρ ≤ eWork w H cw ε e := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _ _ _ _; exact le_rfl
  | add a b iha ihb | cons a b iha ihb =>
      intro ε ρ hρ hok hw; exact Nat.add_le_add (iha ε ρ hρ hok.1 hw.1) (ihb ε ρ hρ hok.2.1 hw.2)
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      intro ε ρ hρ hok hw; exact Nat.add_le_add (iha ε ρ hρ hok.1 hw.1) (ihb ε ρ hρ hok.2 hw.2)
  | appendL _ a b iha ihb =>
      intro ε ρ hρ hok hw; exact Nat.add_le_add (iha ε ρ hρ hok.2.1 hw.1) (ihb ε ρ hρ hok.2.2 hw.2)
  | mulK _ a iha => intro ε ρ hρ hok hw; exact iha ε ρ hρ hok.2.1 hw
  | divK _ a iha | modK _ a iha => intro ε ρ hρ hok hw; exact iha ε ρ hρ hok.2 hw
  | not a iha | fst a iha | snd a iha | inl a iha | inr a iha | some a iha
  | len a iha | tconst a iha => intro ε ρ hρ hok hw; exact iha ε ρ hρ hok hw
  | op o a iha =>
      intro ε ρ hρ hok hw
      have sa := (aExpr_sound w enc H hH a ε ρ hρ hok.1).2
      exact Nat.add_le_add (iha ε ρ hρ hok.1 hw) (hop o _ _ sa hok.2.2)
  | ite c a b ihc iha ihb =>
      intro ε ρ hρ hok hw
      exact Nat.add_le_add (ihc ε ρ hρ hok.1 hw.1)
        (max_le_max (iha ε ρ hρ hok.2.1 hw.2.1) (ihb ε ρ hρ hok.2.2 hw.2.2))
  | tset c a b ihc iha ihb =>
      intro ε ρ hρ hok hw
      exact Nat.add_le_add (Nat.add_le_add (ihc ε ρ hρ hok.1 hw.1) (iha ε ρ hρ hok.2.1 hw.2.1))
        (ihb ε ρ hρ hok.2.2 hw.2.2)
  | letE a b iha ihb =>
      intro ε ρ hρ hok hw
      have sa := (aExpr_sound w enc H hH a ε ρ hρ hok.1).2
      exact Nat.add_le_add (iha ε ρ hρ hok.1 hw.1)
        (ihb (.cons _ ε) (.cons _ ρ) (envSat_cons enc sa hρ) hok.2 hw.2)
  | caseOpt e n s ihe ihn ihs =>
      intro ε ρ hρ hok hw
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      have he := ihe ε ρ hρ hok.1 hw.1
      dsimp only [exprWork, eWork]
      rcases hx : e.eval ρ with _ | v
      · have := ihn ε ρ hρ hok.2.1 hw.2.1; simp only [Option.elim]; omega
      · rw [hx] at se
        have := ihs (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2
        simp only [Option.elim]; omega
  | caseSum e l r ihe ihl ihr =>
      intro ε ρ hρ hok hw
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      have he := ihe ε ρ hρ hok.1 hw.1
      dsimp only [exprWork, eWork]
      rcases hx : e.eval ρ with va | vb
      · rw [hx] at se
        have := ihl (.cons _ ε) (.cons va ρ) (envSat_cons enc se hρ) hok.2.1 hw.2.1
        simp only [Sum.elim_inl]; omega
      · rw [hx] at se
        have := ihr (.cons _ ε) (.cons vb ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2
        simp only [Sum.elim_inr]; omega
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro ε ρ hρ hok hw
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by
        rw [List.length_take]; exact min_le_min le_rfl sl.1
      have hloop := (loopX_le_len_mul K (eWork w H cw (.cons (aExpr w H ε l).1.2 ε) p) (l.eval ρ)
        (fun x hx => ihp (.cons _ ε) (.cons x ρ)
          (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2 hw.2)).trans
        (Nat.mul_le_mul_right _ hlen)
      exact Nat.add_le_add (ihl ε ρ hρ hok.2.1 hw.1) hloop
  | foldrB K l z fb ihl ihz ihf =>
      intro ε ρ hρ hok hw
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have sz := (aExpr_sound w enc H hH z ε ρ hρ hok.2.2.1).2
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2.2
      let rl := aExpr w H ε l
      let rz := aExpr w H ε z
      let sh_top := loopShp _ (fun s => aExpr w H (.cons rl.1.2 (.cons s ε)) fb) rz.1 (min K rl.1.1)
      have hlen : ((l.eval ρ).take K).length ≤ min K rl.1.1 := by
        rw [List.length_take]; exact min_le_min le_rfl sl.1
      have hAll := foldrAll_idx (fun j acc => Sat enc _ (sh j) acc) (fun x => x ∈ (l.eval ρ).take K)
        (fun x acc => fb.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprWork wf fb (.cons x (.cons acc ρ)) ≤
          eWork w H cw (.cons rl.1.2 (.cons sh_top ε)) fb)
        (min K rl.1.1) (z.eval ρ) (sat_mono enc _ _ _ _ h0 sz)
        (fun j x acc hj hx hacc => sat_mono enc _ _ _ _ (hb j hj).2
          (aExpr_sound w enc H hH fb _ _
            (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) (envSat_cons enc hacc hρ))
            (hb j hj).1).2)
        (fun j x acc hj hx hacc =>
          ihf (.cons rl.1.2 (.cons sh_top ε)) (.cons x (.cons acc ρ))
            (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx))
              (envSat_cons enc (sat_mono enc _ _ _ _ (hout j (Nat.le_of_lt hj)) hacc) hρ))
            hw.2.2.1 hw.2.2.2)
        ((l.eval ρ).take K) (fun _ hy => hy) hlen
      exact Nat.add_le_add (Nat.add_le_add (ihl ε ρ hρ hok.2.1 hw.1) (ihz ε ρ hρ hok.2.2.1 hw.2.1))
        ((foldrX_le_of_foldrAll _ _ _ ((l.eval ρ).take K) (z.eval ρ) hAll).trans
          (Nat.mul_le_mul_right _ hlen))

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

/-- Shape-exact static upper bound on `dynX A W c ρ`. -/
@[expose] def cWork (w : ℕ) (H : OpHooks O) (G : IfHooks I) (cw : O.Op → ℕ)
    (ws : (s : I.smp.Samp) → Shp (I.smp.sDom s) → ℕ)
    (wq : (g : I.Tag) → Shp (I.dom g) → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Comp O I Γ t → ℕ
  | _, _, ε, .ret e => eWork w H cw ε e
  | _, _, ε, .bind c k =>
      let rc := aComp w H G ε c
      cWork w H G cw ws wq ε c + cWork w H G cw ws wq (.cons rc.1 ε) k
  | _, _, ε, .ite b c d =>
      eWork w H cw ε b + max (cWork w H G cw ws wq ε c) (cWork w H G cw ws wq ε d)
  | _, _, ε, .caseOpt (t := a) e n s =>
      let re := aExpr w H ε e
      eWork w H cw ε e +
        max (cWork w H G cw ws wq ε n) (cWork w H G cw ws wq (.cons (show Shp a from re.1) ε) s)
  | _, _, ε, .caseSum e l r =>
      let re := aExpr w H ε e
      eWork w H cw ε e +
        max (cWork w H G cw ws wq (.cons re.1.1 ε) l) (cWork w H G cw ws wq (.cons re.1.2 ε) r)
  | _, _, ε, .sample s e => eWork w H cw ε e + ws s (aExpr w H ε e).1
  | _, _, ε, .query g e => eWork w H cw ε e + wq g (aExpr w H ε e).1
  | _, t, ε, .iter n e body =>
      let sh_top := loopShp t (fun s => aComp w H G (.cons s ε) body) (aExpr w H ε e).1 n
      eWork w H cw ε e + n * cWork w H G cw ws wq (.cons sh_top ε) body
  | _, _, ε, .findM K l p | _, _, ε, .anyM K l p | _, _, ε, .mapM K l p =>
      let rl := aExpr w H ε l
      eWork w H cw ε l + min K rl.1.1 * cWork w H G cw ws wq (.cons rl.1.2 ε) p
  | _, _, ε, .consumeFirstM K l p mk =>
      let rl := aExpr w H ε l
      eWork w H cw ε l +
        min K rl.1.1 * (cWork w H G cw ws wq (.cons rl.1.2 ε) p + eWork w H cw (.cons rl.1.2 ε) mk)
  | _, u, ε, .foldM K l z f =>
      let rl := aExpr w H ε l
      let rz := aExpr w H ε z
      let sh_top := loopShp u (fun s => aComp w H G (.cons rl.1.2 (.cons s ε)) f) rz.1 (min K rl.1.1)
      eWork w H cw ε l + eWork w H cw ε z +
        K * cWork w H G cw ws wq (.cons rl.1.2 (.cons sh_top ε)) f

/-- Side obligation for `cWork`. -/
@[expose] def wComp (w : ℕ) (H : OpHooks O) (G : IfHooks I) :
    {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Comp O I Γ t → Prop
  | _, _, ε, .ret e | _, _, ε, .sample _ e | _, _, ε, .query _ e => wExpr w H ε e
  | _, _, ε, .bind c k => wComp w H G ε c ∧ wComp w H G (.cons (aComp w H G ε c).1 ε) k
  | _, _, ε, .ite b c d => wExpr w H ε b ∧ wComp w H G ε c ∧ wComp w H G ε d
  | _, _, ε, .caseOpt (t := a) e n s =>
      wExpr w H ε e ∧ wComp w H G ε n ∧ wComp w H G (.cons (show Shp a from (aExpr w H ε e).1) ε) s
  | _, _, ε, .caseSum e l r =>
      let re := aExpr w H ε e
      wExpr w H ε e ∧ wComp w H G (.cons re.1.1 ε) l ∧ wComp w H G (.cons re.1.2 ε) r
  | _, t, ε, .iter n e body =>
      let sh_top := loopShp t (fun s => aComp w H G (.cons s ε) body) (aExpr w H ε e).1 n
      wExpr w H ε e ∧ (aComp w H G (.cons sh_top ε) body).2 ∧ wComp w H G (.cons sh_top ε) body
  | _, _, ε, .findM _ l p | _, _, ε, .anyM _ l p | _, _, ε, .mapM _ l p =>
      wExpr w H ε l ∧ wComp w H G (.cons (aExpr w H ε l).1.2 ε) p
  | _, _, ε, .consumeFirstM _ l p mk =>
      let rl := aExpr w H ε l
      wExpr w H ε l ∧ wComp w H G (.cons rl.1.2 ε) p ∧ wExpr w H (.cons rl.1.2 ε) mk
  | _, u, ε, .foldM K l z f =>
      let rl := aExpr w H ε l
      let rz := aExpr w H ε z
      let sh_top := loopShp u (fun s => aComp w H G (.cons rl.1.2 (.cons s ε)) f) rz.1 (min K rl.1.1)
      wExpr w H ε l ∧ wExpr w H ε z ∧ (aComp w H G (.cons rl.1.2 (.cons sh_top ε)) f).2 ∧
        wComp w H G (.cons rl.1.2 (.cons sh_top ε)) f

private theorem sSup_le_of_all {S : Set ℕ} {B : ℕ} (h : ∀ v ∈ S, v ≤ B) : sSup S ≤ B := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

private theorem cWork_dynX_le (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (W : SiteD O I) (H : OpHooks O) (G : IfHooks I)
    (hH : H.Sound enc) (hS : G.SmpSound enc) (hA : G.AnsSound enc A) (cw : O.Op → ℕ)
    (ws : (s : I.smp.Samp) → Shp (I.smp.sDom s) → ℕ) (wq : (g : I.Tag) → Shp (I.dom g) → ℕ)
    (hop : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → W.f o x ≤ cw o)
    (hsmp : ∀ s sh x, Sat enc _ sh x → W.s s x ≤ ws s sh)
    (hqry : ∀ g sh x, Sat enc _ sh x → W.q g x ≤ wq g sh) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → (aComp w H G ε c).2 → wComp w H G ε c →
        dynX A W c ρ ≤ cWork w H G cw ws wq ε c := by
  intro Γ t c
  induction c with
  | ret e => intro ε ρ hρ hok hw; exact eWork_le w enc H hH W.f cw hop e ε ρ hρ hok hw
  | bind c k ihc ihk =>
      intro ε ρ hρ hok hw
      have sc := (aComp_sound w enc A H G hH hS hA c ε ρ hρ hok.1).2
      exact dynX_bind_le A W c k ρ (ihc ε ρ hρ hok.1 hw.1)
        (fun x hx => ihk (.cons _ ε) (.cons x ρ) (envSat_cons enc (sc x hx) hρ) hok.2.2 hw.2)
  | ite b c d ihc ihd =>
      intro ε ρ hρ hok hw
      have hb := eWork_le w enc H hH W.f cw hop b ε ρ hρ hok.1 hw.1
      dsimp only [dynX, cWork]; split
      · have := ihc ε ρ hρ hok.2.1 hw.2.1; omega
      · have := ihd ε ρ hρ hok.2.2 hw.2.2; omega
  | caseOpt e n s ihn ihs =>
      intro ε ρ hρ hok hw
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      have he := eWork_le w enc H hH W.f cw hop e ε ρ hρ hok.1 hw.1
      dsimp only [dynX, cWork]
      rcases hx : e.eval ρ with _ | v
      · have := ihn ε ρ hρ hok.2.1 hw.2.1; simp only [Option.elim]; omega
      · rw [hx] at se
        have := ihs (.cons _ ε) (.cons v ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2
        simp only [Option.elim]; omega
  | caseSum e l r ihl ihr =>
      intro ε ρ hρ hok hw
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      have he := eWork_le w enc H hH W.f cw hop e ε ρ hρ hok.1 hw.1
      dsimp only [dynX, cWork]
      rcases hx : e.eval ρ with va | vb
      · rw [hx] at se
        have := ihl (.cons _ ε) (.cons va ρ) (envSat_cons enc se hρ) hok.2.1 hw.2.1
        simp only [Sum.elim_inl]; omega
      · rw [hx] at se
        have := ihr (.cons _ ε) (.cons vb ρ) (envSat_cons enc se hρ) hok.2.2 hw.2.2
        simp only [Sum.elim_inr]; omega
  | sample s e =>
      intro ε ρ hρ hok hw
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      exact Nat.add_le_add (eWork_le w enc H hH W.f cw hop e ε ρ hρ hok.1 hw) (hsmp s _ _ se)
  | query g e =>
      intro ε ρ hρ hok hw
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
      exact Nat.add_le_add (eWork_le w enc H hH W.f cw hop e ε ρ hρ hok.1 hw) (hqry g _ _ se)
  | iter n e body ihb =>
      intro ε ρ hρ hok hw
      have se := (aExpr_sound w enc H hH e ε ρ hρ hok.2.1).2
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2
      have hinv : ∀ j ≤ n, ∀ y ∈ gsupp I A
          (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)), Sat enc _ (sh j) y := by
        intro j hj y hy
        have := gsupp_iterM_fits A (fun B a => B ≤ n → Sat enc _ (sh B) a) 1
          (fun a => wireEval body (.cons a ρ))
          (fun B a ha y hy hB => sat_mono enc _ _ _ _ (hb B (by omega)).2
            ((aComp_sound w enc A H G hH hS hA body _ _ (envSat_cons enc (ha (by omega)) hρ)
              (hb B (by omega)).1).2 y hy))
          j 0 (e.eval ρ) (fun _ => sat_mono enc _ _ _ _ h0 se) y hy
        simpa using this (by simpa using hj)
      refine Nat.add_le_add (eWork_le w enc H hH W.f cw hop e ε ρ hρ hok.2.1 hw.1)
        (Nat.mul_le_mul_left n (sSup_le_of_all ?_))
      rintro _ ⟨k, hk, a, ha, rfl⟩
      have hsa := sat_mono enc _ _ _ _ (hout k (Nat.le_of_lt hk)) (hinv k (Nat.le_of_lt hk) a ha)
      exact ihb (.cons _ ε) (.cons a ρ) (envSat_cons enc hsa hρ) hw.2.1 hw.2.2
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      intro ε ρ hρ hok hw
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by
        rw [List.length_take]; exact min_le_min le_rfl sl.1
      have hloop := (loopX_le_len_mul K (cWork w H G cw ws wq (.cons (aExpr w H ε l).1.2 ε) p)
        (l.eval ρ) (fun x hx => ihp (.cons _ ε) (.cons x ρ)
          (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2 hw.2)).trans
        (Nat.mul_le_mul_right _ hlen)
      exact Nat.add_le_add (eWork_le w enc H hH W.f cw hop l ε ρ hρ hok.2.1 hw.1) hloop
  | consumeFirstM K l p mk ihp =>
      intro ε ρ hρ hok hw
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by
        rw [List.length_take]; exact min_le_min le_rfl sl.1
      have hloop := (loopX_le_len_mul K (cWork w H G cw ws wq (.cons (aExpr w H ε l).1.2 ε) p +
          eWork w H cw (.cons (aExpr w H ε l).1.2 ε) mk) (l.eval ρ) fun x hx => by
            have henv := envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ
            exact Nat.add_le_add (ihp (.cons _ ε) (.cons x ρ) henv hok.2.2.1 hw.2.1)
              (eWork_le w enc H hH W.f cw hop mk (.cons _ ε) (.cons x ρ) henv hok.2.2.2 hw.2.2)).trans
        (Nat.mul_le_mul_right _ hlen)
      exact Nat.add_le_add (eWork_le w enc H hH W.f cw hop l ε ρ hρ hok.2.1 hw.1) hloop
  | foldM K l z f ihf =>
      intro ε ρ hρ hok hw
      have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
      have sz := (aExpr_sound w enc H hH z ε ρ hρ hok.2.2.1).2
      obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2.2
      have hinv : ∀ (xs : List _), (∀ x ∈ xs, Sat enc _ (aExpr w H ε l).1.2 x) →
          xs.length ≤ min K (aExpr w H ε l).1.1 →
          ∀ y ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs),
            Sat enc _ (sh xs.length) y := by
        intro xs hxs hl y hy
        have := gsupp_foldML_fits A (fun B b => B ≤ min K (aExpr w H ε l).1.1 → Sat enc _ (sh B) b)
          (fun x => Sat enc _ (aExpr w H ε l).1.2 x) 1
          (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (fun B x b hx hb' b' hb'' hB => sat_mono enc _ _ _ _ (hb B (by omega)).2
            ((aComp_sound w enc A H G hH hS hA f _ _
              (envSat_cons enc hx (envSat_cons enc (hb' (by omega)) hρ)) (hb B (by omega)).1).2 b' hb''))
          xs 0 (z.eval ρ) hxs (fun _ => sat_mono enc _ _ _ _ h0 sz) y hy
        simpa using this (by simpa using hl)
      refine Nat.add_le_add
        (Nat.add_le_add (eWork_le w enc H hH W.f cw hop l ε ρ hρ hok.2.1 hw.1)
          (eWork_le w enc H hH W.f cw hop z ε ρ hρ hok.2.2.1 hw.2.1))
        (Nat.mul_le_mul_left K (sSup_le_of_all ?_))
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
      have hlenk : ((l.eval ρ).take k).length ≤ min K (aExpr w H ε l).1.1 := by
        rw [List.length_take]; exact min_le_min (Nat.le_of_lt hk) sl.1
      have hsacc := sat_mono enc _ _ _ _ (hout _ hlenk)
        (hinv ((l.eval ρ).take k) (fun u hu => sl.2 u (List.mem_of_mem_take hu)) hlenk acc hacc)
      exact ihf (.cons _ (.cons _ ε)) (.cons x (.cons acc ρ))
        (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) (envSat_cons enc hsacc hρ)) hw.2.2.1 hw.2.2.2

/-- **Generic `aComp` + `cWork` → `SessOK` bridge**. -/
theorem sessOK_of_aComp {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {W : SiteD O I} (H : OpHooks O) (G : IfHooks I)
    (hH : H.Sound enc) (hS : G.SmpSound enc) (hA : G.AnsSound enc A) (cw : O.Op → ℕ)
    (ws : (s : I.smp.Samp) → Shp (I.smp.sDom s) → ℕ) (wq : (g : I.Tag) → Shp (I.dom g) → ℕ)
    (hop : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → W.f o x ≤ cw o)
    (hsmp : ∀ s sh x, Sat enc _ sh x → W.s s x ≤ ws s sh)
    (hqry : ∀ g sh x, Sat enc _ sh x → W.q g x ≤ wq g sh)
    {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (ε : AEnv Γ)
    (henv : ∀ ρ, P ρ → EnvFitsW w enc ρ → EnvSat enc ε ρ) (hok : (aComp w H G ε c).2)
    (hw : wComp w H G ε c)
    (hpost : ∀ ρ y, P ρ → EnvFitsW w enc ρ → Sat enc t (aComp w H G ε c).1 y → Q ρ y)
    (hwork : cWork w H G cw ws wq ε c ≤ B) : SessOK w enc A W P c Q B where
  fits ρ hp hρ := (aComp_sound w enc A H G hH hS hA c ε ρ (henv ρ hp hρ) hok).1
  post ρ hp hρ y hy :=
    hpost ρ y hp hρ ((aComp_sound w enc A H G hH hS hA c ε ρ (henv ρ hp hρ) hok).2 y hy)
  dyn ρ hp hρ :=
    (cWork_dynX_le w enc A W H G hH hS hA cw ws wq hop hsmp hqry c ε ρ
      (henv ρ hp hρ) hok hw).trans hwork

end GenericShapeWork

/-! ## §2. Session Specialization (`sessOpCw1600`, `sessExpr_ok`, `sessOK_ret_aExpr`) -/

section SessionSpecialization

/-- Tight `1600`-factor per-operator charge on pure ops (`pureCw1600`) and `2 * sessCw` else. -/
@[expose] def sessOpCw1600 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K_ml : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) (L G_cap Nb K : ℕ) :
    (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam).Op → ℕ
  | .inl (.inl (.inl (.inl p))) => pureCw1600 ℓ Pt L G_cap Nb K p
  | o => 2 * sessCw ℓ Pt C K_ml Dh encPt encT decT lam L G_cap Nb K o

section AutoVars

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "sBaseIM" => sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I
local notation "WD16" => spqrSiteD1600 (w := w)
local notation "aSessOpsM" => atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam

theorem sessOpCw1600_le_of_gate (hw64 : 64 ≤ w) (qc : QueryCode sBaseIM) (L G_cap Nb K : ℕ)
    (H : OpHooks aSessOpsM) (hH : H.Sound (aEnc ℓ Pt)) (o : (aSessOpsM).Op)
    (s : Shp ((aSessOpsM).dom o)) (x : ((aSessOpsM).dom o).denote) (hx : Sat (aEnc ℓ Pt) _ s x)
    (hf : Fits w (opFitsK * w * ((sessGateHooks w L G_cap Nb K H).opIo o s + 1))) :
    (WD16 (by omega) qc).f o x ≤ sessOpCw1600 ℓ Pt C K_ml Dh encPt encT decT lam L G_cap Nb K o := by
  rcases o with (((p | o₂) | o₃) | o₄) | o₅
  · let Hp : OpHooks (ReductionDsl.atomicPureOps ℓ Pt) :=
      { opShp := fun p' s' => H.opShp (.inl (.inl (.inl (.inl p')))) s'
        opIo := fun p' s' => H.opIo (.inl (.inl (.inl (.inl p')))) s' }
    have hEqIo : (sessGateHooks w L G_cap Nb K H).opIo (.inl (.inl (.inl (.inl p)))) s =
        (pureGateHooks w L G_cap Nb K Hp).opIo p s := by cases p <;> rfl
    rw [hEqIo] at hf
    exact sessPureOpWeight1600_le_of_gate (C := C) (K_ml := K_ml) (Dh := Dh) (encPt := encPt)
      (encT := encT) (decT := decT) (lam := lam) hw64 L G_cap Nb K Hp
      (fun p' s' x' hx' => hH (.inl (.inl (.inl (.inl p')))) s' x' hx') p s x hx hf
  all_goals
    have h1377 := sessOpWeight_le_of_gate hw64 L G_cap Nb K H hH _ s x hx hf
    dsimp only [spqrSiteD1600, SiteD.ofSize, sessOpCw1600]; omega

/-- One-shot `exprFitsW ∧ Sat ∧ exprWork ≤ B` for any `atomicSessionOps` expression `e`. -/
theorem sessExpr_ok (hw64 : 64 ≤ w) (qc : QueryCode sBaseIM) (L G_cap Nb K : ℕ)
    (H : OpHooks aSessOpsM) (hH : H.Sound (aEnc ℓ Pt)) {Γ : List (Ty (atomicSig ℓ Pt))}
    {t : Ty (atomicSig ℓ Pt)} (ε : AEnv Γ) (e : Expr aSessOpsM Γ t) {B : ℕ}
    (hok : (aExpr w (sessGateHooks w L G_cap Nb K H) ε e).2)
    (hw : wExpr w (sessGateHooks w L G_cap Nb K H) ε e)
    (hwork : eWork w (sessGateHooks w L G_cap Nb K H)
      (sessOpCw1600 ℓ Pt C K_ml Dh encPt encT decT lam L G_cap Nb K) ε e ≤ B)
    (ρ : Env Γ) (hρ : EnvSat (aEnc ℓ Pt) ε ρ) :
    exprFitsW w (aEnc ℓ Pt) e ρ ∧
      Sat (aEnc ℓ Pt) t (aExpr w (sessGateHooks w L G_cap Nb K H) ε e).1 (e.eval ρ) ∧
      exprWork (WD16 (by omega) qc).f e ρ ≤ B := by
  have hHg := sessGateHooks_sound w L G_cap Nb K H hH
  obtain ⟨hf, hs⟩ := aExpr_sound w (aEnc ℓ Pt) _ hHg e ε ρ hρ hok
  exact ⟨hf, hs, (eWork_le w (aEnc ℓ Pt) _ hHg (WD16 (by omega) qc).f
    (sessOpCw1600 ℓ Pt C K_ml Dh encPt encT decT lam L G_cap Nb K)
    (fun o s x hx hfit => sessOpCw1600_le_of_gate hw64 qc L G_cap Nb K H hH o s x hx hfit)
    e ε ρ hρ hok hw).trans hwork⟩

/-- One-shot `SessOK` for `.ret e` walked at `sessGateHooks` on `spqrSiteD1600`. -/
theorem sessOK_ret_aExpr (hw64 : 64 ≤ w)
    (A : AnsPred (reSampI sBaseIM (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))))
    (qc : QueryCode sBaseIM) (L G_cap Nb K : ℕ) (H : OpHooks aSessOpsM) (hH : H.Sound (aEnc ℓ Pt))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} {P : Env Γ → Prop}
    (ε : AEnv Γ) (e : Expr aSessOpsM Γ t) {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (henv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hok : (aExpr w (sessGateHooks w L G_cap Nb K H) ε e).2)
    (hw : wExpr w (sessGateHooks w L G_cap Nb K H) ε e)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ →
      Sat (aEnc ℓ Pt) t (aExpr w (sessGateHooks w L G_cap Nb K H) ε e).1 (e.eval ρ) → Q ρ (e.eval ρ))
    (hwork : eWork w (sessGateHooks w L G_cap Nb K H)
      (sessOpCw1600 ℓ Pt C K_ml Dh encPt encT decT lam L G_cap Nb K) ε e ≤ B) :
    SessOK w (aEnc ℓ Pt) A (WD16 (by omega) qc) P (.ret e) Q B :=
  SessOK.ret A (WD16 (by omega) qc)
    (fun ρ hp hρ => (sessExpr_ok hw64 qc L G_cap Nb K H hH ε e hok hw hwork ρ (henv ρ hp hρ)).1)
    (fun ρ hp hρ =>
      hpost ρ hp hρ (sessExpr_ok hw64 qc L G_cap Nb K H hH ε e hok hw hwork ρ (henv ρ hp hρ)).2.1)
    (fun ρ hp hρ => (sessExpr_ok hw64 qc L G_cap Nb K H hH ε e hok hw hwork ρ (henv ρ hp hρ)).2.2)

end AutoVars

end SessionSpecialization

/-! ## §3. `liftSessReC` / `liftSessReE` Unfolding & `renameM` Commutation -/

section LiftSessReAlgebra

/-- Lifted re-sampled `atomicSessionOps` computation (`rfl`-equal to `OuterDFSimBridge.liftSessReC`). -/
@[expose] def liftSessReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (dropSamplePtC (J := sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) c)
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam) c))

@[expose] def liftSessReE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  liftSessReC C K Dh encPt encT decT lam I hw0 (.ret e)

theorem liftSessReC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ a)
    (k : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) (a :: Γ) b) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.bind c k) =
      .bind (liftSessReC C K Dh encPt encT decT lam I hw0 c)
        (liftSessReC C K Dh encPt encT decT lam I hw0 k) := rfl

theorem liftE_of_qFree {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (h : qFree tbl e = true) :
    liftE I E tbl stbl e = .ret e := by
  cases e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a =>
      have h1 : (tbl o).isSome = false := by
        cases hsome : (tbl o).isSome <;> [rfl; simp [qFree, hsome] at h]
      dsimp only [liftE]; simp only [h1, Bool.false_eq_true, ↓reduceDIte, guardQ, h, ↓reduceIte]
  | _ => dsimp only [liftE, guardQ]; rw [h]; rfl

theorem dropSamplePtC_eq_of_eq {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = dropSamplePtC c₂ h₂ := by subst hc; rfl

section LiftQFree

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)

local notation "aOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTbl" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "ptI" => sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "lC" => liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl (ptStbl ℓ Pt W I)

theorem liftSessReE_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr aOps Γ t) (hq : qFree sTbl e = true) :
    liftSessReE C K Dh encPt encT decT lam I hw0 e = .ret e :=
  congrArg (reSampC _)
    (dropSamplePtC_eq_of_eq (J := ptI) (liftE_of_qFree _ _ _ _ e hq) _ rfl)

theorem liftSessReC_ite_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (b : Expr aOps Γ .bool) (c d : Comp aOps (withAtomicSmp I) Γ t) (hb : qFree sTbl b = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
      .ite b (liftSessReC C K Dh encPt encT decT lam I hw0 c)
        (liftSessReC C K Dh encPt encT decT lam I hw0 d) :=
  congrArg (reSampC _) (dropSamplePtC_eq_of_eq (J := ptI) (c₂ := .ite b (lC c) (lC d))
    (by dsimp only [liftC]; simp only [hb, ↓reduceIte]; rfl) _
    (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I sTbl c, noSamplePt_liftC W I sTbl d⟩))

theorem liftSessReC_caseOpt_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr aOps Γ (.opt a)) (n : Comp aOps (withAtomicSmp I) Γ t)
    (s : Comp aOps (withAtomicSmp I) (a :: Γ) t) (he : qFree sTbl e = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
      .caseOpt e (liftSessReC C K Dh encPt encT decT lam I hw0 n)
        (liftSessReC C K Dh encPt encT decT lam I hw0 s) :=
  congrArg (reSampC _) (dropSamplePtC_eq_of_eq (J := ptI) (c₂ := .caseOpt e (lC n) (lC s))
    (by dsimp only [liftC]; simp only [he, ↓reduceIte]; rfl) _
    (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I sTbl n, noSamplePt_liftC W I sTbl s⟩))

theorem liftSessReC_caseSum_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr aOps Γ (.sum a b)) (l : Comp aOps (withAtomicSmp I) (a :: Γ) t)
    (r : Comp aOps (withAtomicSmp I) (b :: Γ) t) (he : qFree sTbl e = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r) =
      .caseSum e (liftSessReC C K Dh encPt encT decT lam I hw0 l)
        (liftSessReC C K Dh encPt encT decT lam I hw0 r) :=
  congrArg (reSampC _) (dropSamplePtC_eq_of_eq (J := ptI) (c₂ := .caseSum e (lC l) (lC r))
    (by dsimp only [liftC]; simp only [he, ↓reduceIte]; rfl) _
    (Bool.and_eq_true_iff.mpr ⟨noSamplePt_liftC W I sTbl l, noSamplePt_liftC W I sTbl r⟩))

theorem liftSessReC_iter_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (n : ℕ) (e : Expr aOps Γ t) (body : Comp aOps (withAtomicSmp I) (t :: Γ) t)
    (he : qFree sTbl e = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.iter n e body) =
      .iter n e (liftSessReC C K Dh encPt encT decT lam I hw0 body) :=
  congrArg (reSampC _) (dropSamplePtC_eq_of_eq (J := ptI) (c₂ := .iter n e (lC body))
    (by dsimp only [liftC]; rw [he]; rfl) _ (noSamplePt_liftC W I sTbl body))

theorem liftSessReC_foldM_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (M : ℕ) (l : Expr aOps Γ (.list a)) (z : Expr aOps Γ u)
    (f : Comp aOps (withAtomicSmp I) (a :: u :: Γ) u)
    (hl : qFree sTbl l = true) (hz : qFree sTbl z = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.foldM M l z f) =
      .foldM M l z (liftSessReC C K Dh encPt encT decT lam I hw0 f) :=
  congrArg (reSampC _) (dropSamplePtC_eq_of_eq (J := ptI) (c₂ := .foldM M l z (lC f))
    (by dsimp only [liftC]; simp only [hl, hz, Bool.and_self, ↓reduceIte]; rfl) _
    (noSamplePt_liftC W I sTbl f))

theorem liftSessReC_query_qFree {Γ : List (Ty (atomicSig ℓ Pt))} (g : I.Tag)
    (e : Expr aOps Γ (I.dom g)) (he : qFree sTbl e = true) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (.query (I := withAtomicSmp I) g e) =
      Comp.query
        (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (Sum.inr (Sum.inr g)) e :=
  congrArg (reSampC _) (dropSamplePtC_eq_of_eq (J := ptI)
    (c₂ := Comp.query (I := withAtomicSmp ptI) (Sum.inr (Sum.inr g)) e)
    (by dsimp only [liftC]; simp only [he, ↓reduceIte]; rfl) _ rfl)

end LiftQFree

private theorem liftRen_comp {S : Sig} {Γ Δ Ε : List (Ty S)} {a : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) => liftRen ξ₂ (liftRen ξ₁ v)) =
      liftRen (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by funext u v; cases v <;> rfl

private theorem expr_renameM_comp {S : Sig} {O : Ops S} {Γ Δ Ε : List (Ty S)} {t : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (e : Expr O Γ t) :
    (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  induction e generalizing Δ Ε <;> simp [Expr.renameM, liftRen_comp, *]

private theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ Ε : List (Ty S)} {t : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (c : Comp O I Γ t) :
    (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  induction c generalizing Δ Ε <;> simp [Comp.renameM, expr_renameM_comp, liftRen_comp, *]

private theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    qFree tbl (e.renameM ξ) = qFree tbl e := by
  induction e generalizing Δ <;> simp [Expr.renameM, qFree, *]

private theorem guardQ_renameM {S : Sig} {O : Ops S} {ι' ι₀ : Type} {T' : OracleSpec ι'}
    {T₀ : OracleSpec ι₀} {I' : Iface S T₀} (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {e' : Expr O Δ t} {e : Expr O Γ t} (he : e' = e.renameM ξ)
    {c₁ : Comp O I' Δ t} {c₂ : Comp O I' Γ t} (hc : c₁ = c₂.renameM ξ) :
    guardQ tbl e' c₁ = (guardQ tbl e c₂).renameM ξ := by
  subst he; dsimp only [guardQ]; rw [qFree_renameM tbl ξ e, hc]; split_ifs <;> rfl

private theorem postE_renameM_liftRen2 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (io : OpQ O T' o) {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (io.postE Γ).renameM (liftRen (liftRen ξ)) = io.postE Δ := by
  dsimp only [OpQ.postE]; rw [expr_renameM_comp]
  congr 1; funext u v; rcases v with _ | _ | v <;> first | rfl | exact nomatch v

@[simp] private theorem liftRen_zero {S : Sig} {Γ Δ : List (Ty S)} {a : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) : liftRen ξ (Var.zero (t := a)) = Var.zero := rfl

@[simp] private theorem liftRen_succ {S : Sig} {Γ Δ : List (Ty S)} {a b : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (v : Var Γ b) :
    liftRen ξ (Var.succ (u := a) v) = Var.succ (ξ v) := rfl

private theorem wk1_renameM_liftRen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (Comp.wk1 (a := a) c).renameM (liftRen ξ) = Comp.wk1 (a := a) (c.renameM ξ) := by
  dsimp only [Comp.wk1]; rw [comp_renameM_comp, comp_renameM_comp]; rfl

private theorem wk2_renameM_liftRen2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (Comp.wk2 (a := a) (b := b) c).renameM (liftRen (liftRen ξ)) =
      Comp.wk2 (a := a) (b := b) (c.renameM ξ) := by
  dsimp only [Comp.wk2, Comp.wk1]; rw [comp_renameM_comp, comp_renameM_comp]; rfl

private theorem liftRen_succ_comm {S : Sig} {Γ Δ : List (Ty S)} {a b : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      liftRen (liftRen ξ) (liftRen (fun ⦃_⦄ (w : Var Γ _) => Var.succ (u := b) w) v)) =
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      liftRen (fun ⦃_⦄ (w : Var Δ _) => Var.succ (u := b) w) (liftRen ξ v)) := by
  funext u v; cases v <;> rfl

private theorem liftE_renameM_local {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    liftE I E tbl stbl (e.renameM ξ) = (liftE I E tbl stbl e).renameM ξ := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      dsimp only [Expr.renameM, liftE]
      split_ifs with h
      · dsimp only [Comp.renameM, Expr.renameM]; rw [iha ξ]
        exact congrArg (Comp.bind _)
          (congrArg₂ Comp.bind rfl (congrArg Comp.ret (postE_renameM_liftRen2 ((tbl o).get h) ξ).symm))
      · apply guardQ_renameM tbl ξ
        · rfl
        · simp only [Comp.renameM, Expr.renameM, liftRen_zero, iha ξ]
  | mulK _ a iha | divK _ a iha | modK _ a iha | not a iha | fst a iha | snd a iha
  | inl a iha | inr a iha | some a iha | len a iha | tconst a iha =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, iha ξ]
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ, iha ξ, ihb ξ,
          wk1_renameM_liftRen]
  | letE a b iha ihb =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · dsimp only [Comp.renameM]; rw [iha ξ, ihb (liftRen ξ)]
  | ite a b c iha ihb ihc =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, iha ξ, ihb ξ, ihc ξ,
          wk1_renameM_liftRen]
  | tset a b c iha ihb ihc =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ, iha ξ, ihb ξ, ihc ξ,
          wk1_renameM_liftRen, wk2_renameM_liftRen2]
  | caseOpt a b c iha ihb ihc =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ, iha ξ, ihb ξ,
          ihc (liftRen ξ), comp_renameM_comp, liftRen_succ_comm]
  | caseSum a b c iha ihb ihc =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, iha ξ, ihb (liftRen ξ),
          ihc (liftRen ξ), comp_renameM_comp, liftRen_succ_comm]
  | findB _ a b iha ihb | anyB _ a b iha ihb | mapB _ a b iha ihb =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, iha ξ, ihb (liftRen ξ),
          comp_renameM_comp, liftRen_succ_comm]
  | foldrB _ a b c iha ihb ihc =>
      dsimp only [Expr.renameM, liftE]; apply guardQ_renameM tbl ξ
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ, iha ξ, ihb ξ,
          ihc (liftRen (liftRen ξ)), comp_renameM_comp]
        congr 5; funext u v; rcases v with _ | _ | v <;> rfl

private theorem liftC_renameM_local {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    liftC I E tbl stbl (c.renameM ξ) = (liftC I E tbl stbl c).renameM ξ := by
  induction c generalizing Δ with
  | ret e => exact liftE_renameM_local I E tbl stbl ξ e
  | bind _ _ ihc ihk => exact congrArg₂ Comp.bind (ihc ξ) (ihk (liftRen ξ))
  | ite b _ _ ihc ihd =>
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ b]; split_ifs
      · dsimp only [Comp.renameM]; rw [ihc ξ, ihd ξ]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftE_renameM_local, ihc ξ, ihd ξ,
          wk1_renameM_liftRen]
  | caseOpt e _ _ ihn ihs =>
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]; split_ifs
      · dsimp only [Comp.renameM]; rw [ihn ξ, ihs (liftRen ξ)]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ, liftE_renameM_local,
          ihn ξ, ihs (liftRen ξ), comp_renameM_comp, liftRen_succ_comm]
  | caseSum e _ _ ihl ihr =>
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]; split_ifs
      · dsimp only [Comp.renameM]; rw [ihl (liftRen ξ), ihr (liftRen ξ)]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftE_renameM_local, ihl (liftRen ξ),
          ihr (liftRen ξ), comp_renameM_comp, liftRen_succ_comm]
  | sample s e =>
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]
      by_cases h1 : (stbl s).isSome = true <;> by_cases h2 : qFree tbl e = true <;>
        simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Comp.renameM,
          Expr.renameM, liftE_renameM_local] <;> rfl
  | query _ e =>
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.renameM, Expr.renameM,
          liftE_renameM_local] <;> rfl
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]; split_ifs
      · dsimp only [Comp.renameM]; rw [ih (liftRen ξ)]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftE_renameM_local, ih (liftRen ξ),
          comp_renameM_comp, liftRen_succ_comm]
  | consumeFirstM K l p mk ihp =>
      dsimp only [Comp.renameM, liftC]
      rw [qFree_renameM tbl ξ l, qFree_renameM tbl (liftRen ξ) mk]; split_ifs
      · dsimp only [Comp.renameM]; rw [ihp (liftRen ξ)]
      · dsimp only [Comp.renameM, Expr.renameM]
        rw [liftE_renameM_local, liftE_renameM_local, ihp (liftRen ξ), comp_renameM_comp,
          comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]
        exact congrArg₂
          (fun mk' p' => Comp.bind (Comp.renameM ξ (liftE I E tbl stbl l))
            (.bind (.mapM K (.var .zero) (.bind mk' (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
              (.bind (.consumeFirstM K (.var .zero) (.bind (.ret (.fst (.var .zero))) p')
                  (.pair (.snd (.var .zero)) (.snd (.var .zero))))
                (.ret (.pair (.fst (.var .zero)) (.mapB K (.snd (.var .zero)) (.fst (.var .zero))))))))
          (congrArg (fun f' => Comp.renameM f' (liftE I E tbl stbl mk)) (by funext u v; cases v <;> rfl))
          (congrArg (fun f' => Comp.renameM f' (liftC I E tbl stbl p)) (by funext u v; cases v <;> rfl))
  | foldM K l z f ihf =>
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ l, qFree_renameM tbl ξ z]; split_ifs
      · dsimp only [Comp.renameM]; rw [ihf (liftRen (liftRen ξ))]
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ, liftE_renameM_local,
          ihf (liftRen (liftRen ξ)), comp_renameM_comp]
        congr 4; funext u v; rcases v with _ | _ | v <;> rfl

theorem dropSamplePtC_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  induction c generalizing Δ with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      dsimp only [Comp.renameM, dropSamplePtC]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | foldM _ _ _ _ ih =>
      exact congrArg _ (ih _ h h')
  | consumeFirstM _ _ _ _ ih =>
      exact congrArg (fun x => Comp.consumeFirstM _ _ x _) (ih _ h h')

theorem reSampC_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  induction c generalizing Δ <;> (simp [Comp.renameM, reSampC, *]; try rfl)

/-- Exact commutation of `liftSessReC` with arbitrary variable renamings `ξ`. -/
theorem liftSessReC_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t) :
    liftSessReC C K Dh encPt encT decT lam I hw0 (c.renameM ξ) =
      (liftSessReC C K Dh encPt encT decT lam I hw0 c).renameM ξ := by
  dsimp only [liftSessReC]
  have hlift := liftC_renameM_local (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) ξ c
  refine Eq.trans ?_ (reSampC_renameM_local _ ξ _)
  refine congrArg (reSampC _) ?_
  have hdrop : ∀ {c₁ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Δ t}
      {c₂ : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
        (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t}
      (hc : c₁ = c₂.renameM ξ) (h₁ : noSamp isSamplePt c₁ = true)
      (h₂ : noSamp isSamplePt c₂ = true),
      dropSamplePtC c₁ h₁ = (dropSamplePtC c₂ h₂).renameM ξ := by
    intro c₁ c₂ hc h₁ h₂; subst hc; exact dropSamplePtC_renameM ξ c₂ h₂ h₁
  exact hdrop hlift _ _

/-- Exact commutation of `liftSessReE` with arbitrary variable renamings `ξ`. -/
theorem liftSessReE_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW} (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    (hw0 : 0 < w) {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ t) :
    liftSessReE C K Dh encPt encT decT lam I hw0 (e.renameM ξ) =
      (liftSessReE C K Dh encPt encT decT lam I hw0 e).renameM ξ :=
  liftSessReC_renameM C K Dh encPt encT decT lam I hw0 ξ (.ret e)

end LiftSessReAlgebra

end Computational.Proofs.WordRAM.Session.OuterDFSimDFSOKLift
