/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.InlineOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BlobEqW  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.LoopBaseExt  -- proof-setup: allow-public-import

/-! # Inline blob-equality entries (lane L1a) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineBlobEq

open _root_.ReductionDsl (Sig Ty Ops Expr Env atomicSig atomicPureOps)
open _root_.MainSecurity (BitCodec RAMMacros)
open Interface (Repr)
open ExprCompile (Gen ExtCode)
open ExprCompileOn (ExtOKOn)
open InlineOps (InlineOp InlineTbl withInlineE extOKOn_withInlineE_covers)
open LoopBaseExt (loopBase)
open Templates.BlobEqW (BlobEqSpec codeBlobEq gen_blobEq atomicPureBlobEq?
  blobEqFin blobEqFin_detBT4 castDomProd)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open Touched.Basic (genTouched_un InlineOp.OKT InlineTbl.OKT)

variable {S : Sig} {O : Ops S}

@[expose] def blobEqOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : BlobEqSpec enc o) : InlineOp O o :=
  ⟨codeBlobEq w, (· + 48), opReq, sp.extra w⟩

@[expose] def blobEqTbl (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) : InlineTbl O :=
  fun o => (spec? o).map (blobEqOp w)

theorem blobEqTbl_OK (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) :
    (blobEqTbl w spec?).OK w enc B := fun o _ h => by
  unfold blobEqTbl at h; cases hs : spec? o <;> rw [hs] at h <;> cases h
  exact fun _ _ => gen_blobEq o _

theorem blobEqTbl_covers (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) {o : O.Op} {sp : BlobEqSpec enc o}
    (h : spec? o = some sp) : (blobEqTbl w spec?).Covers o := by
  unfold InlineTbl.Covers blobEqTbl; rw [h]; exact Option.some_ne_none _

@[expose] def atomicBlobEqTbl (w ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    InlineTbl (atomicPureOps ℓ Pt) :=
  blobEqTbl w (atomicPureBlobEq? ℓ Pt)

private theorem repr_cast_prod {w hb hp x : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {mem : Nat → Nat} {t : Ty S} {b₁ b₂ : S.Base} (h : t = .prod (.base b₁) (.base b₂))
    {v : t.denote} (hr : Repr w enc hb hp mem t v x) :
    Repr w enc hb hp mem (.prod (.base b₁) (.base b₂)) (castDomProd h v) x := by
  cases h; exact hr

theorem blobEqOp_OKT (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op}
    (sp : BlobEqSpec enc o) : InlineOp.OKT w enc B (blobEqOp w sp) :=
  InlineOp.OKT.of_OK (fun _ _ => gen_blobEq o sp) fun M _ a _ la _ _ hA =>
    genTouched_un (Expr.op o a) a (fun _ dst oF => blobEqFin w dst oF) 48
      (fun ρ => sp.extra w (a.eval ρ)) hA le_rfl
      (fun _ => by simp only [Expr.cost, blobEqOp, Nat.mul_add]; omega) (fun _ h => h.1)
      fun p _ dst room oP hroom hblk ρ hb _ spec _ _ =>
        let xy := castDomProd sp.hdom (a.eval ρ)
        (blobEqFin_detBT4 (spec := spec) (w := w) (M := M) (p := p) (enc := enc) xy.1 xy.2 hb
          dst room (oP + la) (max 1 (max w (max dst (oP + la + 48)))) hroom hblk
          (by omega) (by omega) (by omega) (by omega)).toBlockExitsTouched.mono
          (fun _ _ ⟨⟨_, _, hb0, hw, hbh, hfit, _⟩, _, hr⟩ =>
            ⟨⟨hw, hb0, hbh, hfit⟩, repr_cast_prod sp.hdom hr⟩) (fun _ _ _ => le_rfl)

theorem blobEqTbl_OKT (w B : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    (spec? : (o : O.Op) → Option (BlobEqSpec enc o)) :
    InlineTbl.OKT w enc B (blobEqTbl w spec?) := fun o _ h => by
  unfold blobEqTbl at h; cases hs : spec? o <;> rw [hs] at h <;> cases h
  exact blobEqOp_OKT w B _

theorem atomicBlobEqTbl_OKT (w B ℓ : Nat) (Pt : Type) [BitCodec Pt] :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicBlobEqTbl w ℓ Pt) :=
  blobEqTbl_OKT w B _

theorem loopBase_extOKOn {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (hB : 28 ≤ B) :
    ExtOKOn (fun _ => False) w M enc B (loopBase O) where
  findB_ok K l q _ _ _ _ _ _ _ _ hl hq := Templates.ListSearch.gen_findB K l q hl hq (by omega)
  anyB_ok K l q _ _ _ _ _ _ _ _ hl hq := Templates.ListSearch.gen_anyB K l q hl hq (by omega)
  mapB_ok K l f _ _ _ _ _ _ _ _ hl hf := Templates.ListMap.gen_mapB K l f hl hf hB
  foldrB_ok K l z f _ _ _ _ _ _ _ _ _ _ _ _ hl hz hf :=
    Templates.ListMap.gen_foldrB K l z f hl hz hf (by omega)
  op_ok _ _ _ _ _ _ h _ := h.elim

@[expose] def inlineE (t : InlineTbl O) : ExtCode O := withInlineE (loopBase O) t

theorem inlineE_extOKOn {w B : Nat} {M : RAMMacros}
    {enc : (b : S.Base) → S.den b → List Bool} (t : InlineTbl O) (hB : 28 ≤ B)
    (ht : t.OK w enc B) : ExtOKOn t.Covers w M enc B (inlineE t) :=
  extOKOn_withInlineE_covers _ t (loopBase_extOKOn hB) ht

end Computational.Proofs.WordRAM.Compile.InlineBlobEq
