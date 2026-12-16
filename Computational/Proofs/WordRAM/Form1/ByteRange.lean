/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.BlobLenLe  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroWord.Ser  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRangePq  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.ReductionDsl.IoCapTables

/-!
# Byte-range reach for the dynamic `dynX` layer (`ByteRange`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.ByteRange

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface pqAtomicSig)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.ReductionDsl.CostAlg.IoWork (ExprCalls foldrAll)
open Computational.Proofs.WordRAM.Compile.NatRange (Shp Sat AEnv EnvSat OpHooks IfHooks aExpr
  aComp aExpr_sound envSat_cons loop_family sat_mono foldr_idx)

section Generic

variable {S : Sig} {O : Ops S}

theorem foldrAll_idx {α β : Type} (P : Nat → β → Prop) (Qx : α → Prop) (F : α → β → β)
    (R : α → β → Prop) (m : Nat) (z : β) (h0 : P 0 z)
    (hs : ∀ j x b, j < m → Qx x → P j b → P (j + 1) (F x b))
    (hr : ∀ j x b, j < m → Qx x → P j b → R x b) :
    ∀ ys : List α, (∀ y ∈ ys, Qx y) → ys.length ≤ m → foldrAll F R ys z
  | [], _, _ => trivial
  | y :: ys, hq, hl =>
    have hys : ∀ u ∈ ys, Qx u := fun u hu => hq u (List.mem_cons_of_mem y hu)
    ⟨hr _ y _ hl (hq y List.mem_cons_self)
        (foldr_idx P Qx F m z h0 hs ys hys (Nat.le_of_lt hl)),
      foldrAll_idx P Qx F R m z h0 hs hr ys hys (Nat.le_of_lt hl)⟩

theorem aExpr_calls (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O)
    (hH : H.Sound enc) (Q : (o : O.Op) → (O.dom o).denote → Prop)
    (hQ : ∀ o s x, Sat enc _ s x → Fits w (opFitsK * w * (H.opIo o s + 1)) → Q o x) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : AEnv Γ) (ρ : Env Γ), EnvSat enc ε ρ →
      (aExpr w H ε e).2 → ExprCalls Q e ρ := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _ _ _ _; trivial
  | not _ ih | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | tconst _ ih | len _ ih =>
    intro ε ρ hρ hok; exact ih ε ρ hρ hok
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih =>
    intro ε ρ hρ hok; first | exact ih ε ρ hρ hok.2.1 | exact ih ε ρ hρ hok.2
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | tget _ _ iha ihb =>
    intro ε ρ hρ hok
    exact ⟨iha ε ρ hρ hok.1, by first | exact ihb ε ρ hρ hok.2.1 | exact ihb ε ρ hρ hok.2⟩
  | appendL _ _ _ iha ihb =>
    intro ε ρ hρ hok; exact ⟨iha ε ρ hρ hok.2.1, ihb ε ρ hρ hok.2.2⟩
  | ite _ _ _ ih1 ih2 ih3 | tset _ _ _ ih1 ih2 ih3 =>
    intro ε ρ hρ hok; exact ⟨ih1 ε ρ hρ hok.1, ih2 ε ρ hρ hok.2.1, ih3 ε ρ hρ hok.2.2⟩
  | caseOpt e n s ihe ihn ihs =>
    intro ε ρ hρ hok; have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
    refine ⟨ihe ε ρ hρ hok.1, ?_⟩
    rcases hx : e.eval ρ with _ | x
    · exact ihn ε ρ hρ hok.2.1
    · rw [hx] at se; exact ihs (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.2
  | caseSum e l r ihe ihl ihr =>
    intro ε ρ hρ hok; have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
    refine ⟨ihe ε ρ hρ hok.1, ?_⟩
    rcases hx : e.eval ρ with x | x
    · rw [hx] at se; exact ihl (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.1
    · rw [hx] at se; exact ihr (.cons _ ε) (.cons x ρ) (envSat_cons enc se hρ) hok.2.2
  | letE e b ihe ihb =>
    intro ε ρ hρ hok; have se := (aExpr_sound w enc H hH e ε ρ hρ hok.1).2
    exact ⟨ihe ε ρ hρ hok.1, ihb (.cons _ ε) (.cons _ ρ) (envSat_cons enc se hρ) hok.2⟩
  | op o a iha =>
    intro ε ρ hρ hok; have sa := (aExpr_sound w enc H hH a ε ρ hρ hok.1).2
    exact ⟨iha ε ρ hρ hok.1, hQ o _ _ sa hok.2.2⟩
  | findB _ l _ ihl ihp | anyB _ l _ ihl ihp | mapB _ l _ ihl ihp =>
    intro ε ρ hρ hok; have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
    exact ⟨ihl ε ρ hρ hok.2.1, fun x hx => ihp (.cons _ ε) (.cons x ρ)
      (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2⟩
  | foldrB K l z f ihl ihz ihf =>
    intro ε ρ hρ hok
    have sl := (aExpr_sound w enc H hH l ε ρ hρ hok.2.1).2
    have sz := (aExpr_sound w enc H hH z ε ρ hρ hok.2.2.1).2
    obtain ⟨sh, _, h0, hb, _, _, _⟩ := loop_family _ _ _ _ _ hok.2.2.2
    have henv : ∀ j x acc, j < min K (aExpr w H ε l).1.1 → x ∈ (l.eval ρ).take K →
        Sat enc _ (sh j) acc → EnvSat enc (.cons (aExpr w H ε l).1.2 (.cons (sh j) ε))
          (.cons x (.cons acc ρ)) := fun _ _ _ _ hx hacc =>
      envSat_cons enc (sl.2 _ (List.mem_of_mem_take hx)) (envSat_cons enc hacc hρ)
    exact ⟨ihl ε ρ hρ hok.2.1, ihz ε ρ hρ hok.2.2.1,
      foldrAll_idx (fun j b => Sat enc _ (sh j) b) (fun x => x ∈ (l.eval ρ).take K)
        (fun y acc => f.eval (.cons y (.cons acc ρ))) _ (min K (aExpr w H ε l).1.1) (z.eval ρ)
        (sat_mono enc _ _ _ _ h0 sz)
        (fun j x b hj hx hb' => sat_mono enc _ _ _ _ (hb j hj).2
          (aExpr_sound w enc H hH f _ _ (henv j x b hj hx hb') (hb j hj).1).2)
        (fun j x b hj hx hb' => ihf _ _ (henv j x b hj hx hb') (hb j hj).1)
        _ (fun _ hy => hy) (by rw [List.length_take]; exact min_le_min le_rfl sl.1)⟩

@[expose] def famOk (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : Nat)
    (P : Shp u → Prop) : Prop :=
  P (Computational.Proofs.WordRAM.Compile.NatRange.Shp.max u z (B z).1) ∧
    ∀ j, j ≤ m → P (Computational.Proofs.WordRAM.Compile.NatRange.Shp.addMul u
      (Computational.Proofs.WordRAM.Compile.NatRange.Shp.max u z (B z).1) j
      (Computational.Proofs.WordRAM.Compile.NatRange.Shp.sub u
        (B (Computational.Proofs.WordRAM.Compile.NatRange.Shp.max u z (B z).1)).1
        (Computational.Proofs.WordRAM.Compile.NatRange.Shp.max u z (B z).1)))

variable {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def gComp (w : Nat) (H : OpHooks O) (G : IfHooks I) (PG : (t : Ty S) → Shp t → Prop) :
    {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Comp O I Γ t → Prop
  | _, _, ε, .ret e => PG _ (aExpr w H ε e).1
  | _, _, ε, .bind c k =>
    gComp w H G PG ε c ∧ gComp w H G PG (.cons (aComp w H G ε c).1 ε) k
  | _, _, ε, .ite b c d =>
    PG _ (aExpr w H ε b).1 ∧ gComp w H G PG ε c ∧ gComp w H G PG ε d
  | _, _, ε, .caseOpt (t := t) e n s =>
    PG _ (aExpr w H ε e).1 ∧ gComp w H G PG ε n ∧
      gComp w H G PG (.cons (show Shp t from (aExpr w H ε e).1) ε) s
  | _, _, ε, .caseSum e l r =>
    PG _ (aExpr w H ε e).1 ∧ gComp w H G PG (.cons (aExpr w H ε e).1.1 ε) l ∧
      gComp w H G PG (.cons (aExpr w H ε e).1.2 ε) r
  | _, _, ε, .sample _ e => PG _ (aExpr w H ε e).1
  | _, _, ε, .query _ e => PG _ (aExpr w H ε e).1
  | _, t, ε, .iter n e body =>
    PG _ (aExpr w H ε e).1 ∧
      famOk t (fun s => aComp w H G (.cons s ε) body) (aExpr w H ε e).1 n
        (fun s => (aComp w H G (.cons s ε) body).2 ∧ gComp w H G PG (.cons s ε) body)
  | _, _, ε, .findM _ l p =>
    PG _ (aExpr w H ε l).1 ∧ gComp w H G PG (.cons (aExpr w H ε l).1.2 ε) p
  | _, _, ε, .anyM _ l p =>
    PG _ (aExpr w H ε l).1 ∧ gComp w H G PG (.cons (aExpr w H ε l).1.2 ε) p
  | _, _, ε, .mapM _ l f =>
    PG _ (aExpr w H ε l).1 ∧ gComp w H G PG (.cons (aExpr w H ε l).1.2 ε) f
  | _, _, ε, .consumeFirstM _ l p mk =>
    PG _ (aExpr w H ε l).1 ∧ gComp w H G PG (.cons (aExpr w H ε l).1.2 ε) p ∧
      PG _ (aExpr w H (.cons (aExpr w H ε l).1.2 ε) mk).1
  | _, u, ε, .foldM K l z f =>
    PG _ (aExpr w H ε l).1 ∧ PG _ (aExpr w H ε z).1 ∧
      famOk u (fun s => aComp w H G (.cons (aExpr w H ε l).1.2 (.cons s ε)) f)
        (aExpr w H ε z).1 (min K (aExpr w H ε l).1.1)
        (fun s => (aComp w H G (.cons (aExpr w H ε l).1.2 (.cons s ε)) f).2 ∧
          gComp w H G PG (.cons (aExpr w H ε l).1.2 (.cons s ε)) f)

@[expose] def RX (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O)
    (PG : (t : Ty S) → Shp t → Prop) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (ρ : Env Γ) : Prop :=
  ∃ ε : AEnv Γ, EnvSat enc ε ρ ∧ (aExpr w H ε e).2 ∧ PG _ (aExpr w H ε e).1

end Generic

section Pq

open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)

private theorem encodeList_length {α : Type} [MainSecurity.BitCodec α] (k : Nat)
    (h : ∀ a : α, (MainSecurity.BitCodec.encode a).length = k) :
    ∀ l : List α, (MainSecurity.instBitCodecList.encodeList l).length = (k + 1) * l.length + 1
  | [] => by simp [MainSecurity.instBitCodecList.encodeList]
  | a :: l => by
    simp only [MainSecurity.instBitCodecList.encodeList, List.length_cons, List.length_append, h a,
      encodeList_length k h l]
    rw [Nat.mul_succ]; omega

theorem sEnc_pbytes_length (w : PNat) (x : pqAtomicSig.den (.pbytes w)) :
    (sEnc (S := pqAtomicSig) (.pbytes w) x).length = 9 * x.length + 1 :=
  encodeList_length (α := UInt8) 8 (fun a => by
    show (List.ofFn fun (i : Fin 8) => a.toBitVec.getLsbD i.val).length = 8; simp) x

theorem sEnc_bytes_length (w : PNat) (x : pqAtomicSig.den (.bytes w)) :
    (sEnc (S := pqAtomicSig) (.bytes w) x).length = 9 * x.length + 1 :=
  encodeList_length (α := BitVec 8) 8 (fun a => by
    show (List.ofFn fun (i : Fin 8) => a.getLsbD i.val).length = 8; simp) x

end Pq

end Computational.Proofs.WordRAM.Form1.ByteRange
