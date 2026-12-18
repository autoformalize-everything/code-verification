/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkDef  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.LenAIRfl

/-!
# Split Kernel `kiOkMeta` Certificate — `accArmPost` (`KiV2ShcrOkCertsD2`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD2

open _root_.ReductionDsl (Comp Expr Ops Sig Ty Var pqAtomicOps pqAtomicSig pqPrimIface)
open _root_.SignalPqxdh.LegacyCosted (pqSig pqxdhOps)
open SignalPqxdh.AtomicLift (compRename exprRename mapComp mapExpr mapKeyIndPrimTag tlPrimKeyInd)
open SignalPqxdh.Security.ReductionDsl.KindSplit.KeyIndCoreK (runAt2 runAt5)
open AuthMkSimDynXEval (LoopCapTag exprLoopCaps)
open AuthSigValLev (compLNOk exprDelta exprLNOk isNatLit? sampIdxCap sumCapsComp sumCapsExpr)
open PqCanonKiShcrArms (isKiCapTag)
open PqCanonKiShcrCerts (accArmPost2G csAccPost eraseLoopsC eraseLoopsE kiS0)
open KiV2ShcrOkDef (chkE compMetaOk exprOkE kiOkMeta pqPrimToSigDdhC)

section FastMetaRec

private structure EMeta where
  lnOk : Bool
  delta : ℕ
  sumCaps : ℕ
  okE : Bool
  nCaps : ℕ

private def isNatLitG? {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S} : Expr O Γ t → Option ℕ
  | .nat k => some k
  | _ => none

private def emAdd (na nb : Option ℕ) (fa fb : EMeta) : EMeta :=
  let (ln, d) := match nb with
    | some k => (fa.lnOk, fa.delta + k)
    | none => match na with
      | some k => (fb.lnOk, k + fb.delta)
      | none => (false, fa.delta + fb.delta)
  ⟨ln, d, fa.sumCaps + fb.sumCaps, fa.okE && fb.okE, fa.nCaps + fb.nCaps⟩

private def emComb2 (a b : EMeta) : EMeta :=
  ⟨a.lnOk && b.lnOk, a.delta + b.delta, a.sumCaps + b.sumCaps, a.okE && b.okE, a.nCaps + b.nCaps⟩

private def emComb3 (a b c : EMeta) : EMeta :=
  ⟨a.lnOk && b.lnOk && c.lnOk, a.delta + b.delta + c.delta, a.sumCaps + b.sumCaps + c.sumCaps,
    a.okE && b.okE && c.okE, a.nCaps + b.nCaps + c.nCaps⟩

private noncomputable def emRec {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : EMeta :=
  @Expr.rec S O (fun _ _ _ => EMeta)
    (fun _ => ⟨true, 0, 0, true, 0⟩)
    ⟨true, 0, 0, true, 0⟩
    (fun _ => ⟨true, 0, 0, true, 0⟩)
    (fun n => ⟨true, 0, n, true, 0⟩)
    (fun a b fa fb => emAdd (isNatLitG? a) (isNatLitG? b) fa fb)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun k _ fa => ⟨false, fa.delta, k + fa.sumCaps, fa.okE, fa.nCaps⟩)
    (fun k _ fa => ⟨fa.lnOk, fa.delta, k + fa.sumCaps, fa.okE, fa.nCaps⟩)
    (fun k _ fa => ⟨fa.lnOk, fa.delta, k + fa.sumCaps, fa.okE, fa.nCaps⟩)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ fa => fa)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ _ _ fc fa fb => emComb3 fc fa fb)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ fa => fa)
    (fun _ fa => fa)
    (fun _ fa => fa)
    (fun _ fa => fa)
    ⟨true, 0, 0, true, 0⟩
    (fun _ fa => fa)
    (fun _ _ _ fe fn fs => emComb3 fe fn fs)
    (fun _ _ _ fe fl fr => emComb3 fe fl fr)
    (fun _ _ fa fb => emComb2 fa fb)
    (fun _ _ fa => fa)
    ⟨true, 0, 0, true, 0⟩
    (fun _ _ fx fl => ⟨fx.lnOk && fl.lnOk, fx.delta + fl.delta + 1, fx.sumCaps + fl.sumCaps,
      fx.okE && fl.okE, fx.nCaps + fl.nCaps⟩)
    (fun _ fl => fl)
    (fun _ _ fn fl => emComb2 fn fl)
    (fun _ _ _ fa fb => ⟨fa.lnOk && fb.lnOk, fa.delta + fb.delta, fa.sumCaps + fb.sumCaps,
      false, fa.nCaps + fb.nCaps⟩)
    (fun _ _ _ fl fp => ⟨fl.lnOk && fp.lnOk, fl.delta + fp.delta, fl.sumCaps + fp.sumCaps,
      fl.okE && fp.okE, (fl.nCaps + fp.nCaps) + 1⟩)
    (fun _ _ _ fl fp => ⟨fl.lnOk && fp.lnOk, fl.delta + fp.delta, fl.sumCaps + fp.sumCaps,
      fl.okE && fp.okE, (fl.nCaps + fp.nCaps) + 1⟩)
    (fun _ _ _ fl ff => ⟨fl.lnOk && ff.lnOk, fl.delta + ff.delta, fl.sumCaps + ff.sumCaps,
      fl.okE && ff.okE, (fl.nCaps + ff.nCaps) + 1⟩)
    (fun _ _ _ _ fl fz ff => ⟨fl.lnOk && fz.lnOk && ff.lnOk, fl.delta + fz.delta,
      fl.sumCaps + fz.sumCaps + ff.sumCaps, fl.okE && fz.okE && ff.okE && (ff.delta == 0),
      (fl.nCaps + fz.nCaps + ff.nCaps) + 1⟩)
    (fun _ fa => fa)
    (fun _ _ fm fi => emComb2 fm fi)
    (fun _ _ _ fm fi fa => emComb3 fm fi fa)
    Γ t e

private theorem isNatLitG?_erase {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) : isNatLit? (eraseLoopsE e) = isNatLitG? e := by
  cases e <;> rfl

private theorem isNatLitG?_rename {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (r : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) :
    isNatLitG? (exprRename r e) = isNatLitG? e := by
  cases e <;> rfl

private theorem isNatLitG?_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    isNatLitG? (mapExpr e) = isNatLitG? e := by
  cases e with
  | op o _ =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> rfl
  | _ => rfl

private theorem emRec_atom_eq {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) :
    emRec e =
      ⟨exprLNOk (eraseLoopsE e), exprDelta (eraseLoopsE e), sumCapsExpr (eraseLoopsE e),
        exprOkE (eraseLoopsE e), (exprLoopCaps (eraseLoopsE e)).length⟩ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb =>
    change emAdd (isNatLitG? a) (isNatLitG? b) (emRec a) (emRec b) = _
    rw [iha, ihb]
    simp only [emAdd, eraseLoopsE, exprLNOk, exprDelta, sumCapsExpr, exprOkE, exprLoopCaps,
      List.length_append, isNatLitG?_erase]
    cases isNatLitG? b <;> cases isNatLitG? a <;> rfl
  | _ =>
    dsimp only [emRec] at *
    simp only [*, eraseLoopsE, exprLNOk, exprDelta, sumCapsExpr, exprOkE,
      exprLoopCaps, Nat.zero_mul, Nat.add_zero, Nat.zero_add, List.length_cons, List.length_append]
    first | done | rfl

private theorem emRec_rename {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)} {t : Ty S}
    (r : ∀ {a}, Var Γ a → Var Δ a) (e : Expr O Γ t) :
    emRec (exprRename r e) = emRec e := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb =>
    change emAdd (isNatLitG? (exprRename r a)) (isNatLitG? (exprRename r b))
      (emRec (exprRename r a)) (emRec (exprRename r b)) =
      emAdd (isNatLitG? a) (isNatLitG? b) (emRec a) (emRec b)
    rw [isNatLitG?_rename, isNatLitG?_rename, iha, ihb]
  | _ =>
    dsimp only [exprRename, emRec] at *
    simp only [*]

private theorem emRec_mapExpr {Γ : List (Ty pqSig)} {t : Ty pqSig} (e : Expr pqxdhOps Γ t) :
    emRec (mapExpr e) = emRec e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add a b iha ihb =>
    change emAdd (isNatLitG? (mapExpr a)) (isNatLitG? (mapExpr b))
      (emRec (mapExpr a)) (emRec (mapExpr b)) =
      emAdd (isNatLitG? a) (isNatLitG? b) (emRec a) (emRec b)
    rw [isNatLitG?_mapExpr, isNatLitG?_mapExpr, iha, ihb]
  | op o _ ih =>
    rcases o with (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_⟩ | ⟨_, _⟩ | _) | (_ | _ | _ | _) <;> exact ih
  | _ =>
    dsimp only [mapExpr, emRec] at *
    simp only [*]

private def chkEM (cs : List LoopCapTag) (m : EMeta) : Option (ℕ × ℕ × List LoopCapTag) :=
  if m.lnOk && m.okE && decide (m.nCaps ≤ cs.length) then
    some (m.sumCaps, m.delta, cs.drop m.nCaps)
  else none

private def cmBind (a : Option (ℕ × ℕ × List LoopCapTag))
    (k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k cs1 with
    | some (sb, db, cs2) => some (sa + sb, da + db, cs2)
    | none => none
  | none => none

private def cmBind3 (a : Option (ℕ × ℕ × List LoopCapTag))
    (k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k1 cs1 with
    | some (sb, db, cs2) =>
      match k2 cs2 with
      | some (sc, dc, cs3) => some (sa + sb + sc, da + db + dc, cs3)
      | none => none
    | none => none
  | none => none

private def cmBindMul (a : Option (ℕ × ℕ × List LoopCapTag))
    (k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k cs1 with
    | some (sb, db, cs2) => some (sa + sb, da + 330 * db, cs2)
    | none => none
  | none => none

private def cmBind3Mul (a : Option (ℕ × ℕ × List LoopCapTag))
    (k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)) : Option (ℕ × ℕ × List LoopCapTag) :=
  match a with
  | some (sa, da, cs1) =>
    match k1 cs1 with
    | some (sb, db, cs2) =>
      match k2 cs2 with
      | some (sc, dc, cs3) => some (sa + sb + sc, da + db + 330 * dc, cs3)
      | none => none
    | none => none
  | none => none

private def legSampCap : _root_.SignalPqxdh.LegacyCosted.PSamp → ℕ
  | .index N => N
  | _ => 0

private noncomputable def legPrimMeta {Γ : List (Ty pqSig)} (g : _root_.SignalPqxdh.LegacyCosted.PTag)
    (e : Expr pqxdhOps Γ g.dom) (cs : List LoopCapTag) : Option (ℕ × ℕ × List LoopCapTag) :=
  match g with
  | .x25519 | .x25519Base | .isCanonical | .pow8 | .sigPkGen
  | .sigSign _ | .sigVerify _ | .kemKeyGen | .kemEncaps | .kemDecaps | .hkdfDerive96 _ =>
    chkEM cs (emRec e)
  | _ => some (0, 0, cs)

private noncomputable def cmRecA {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag) :=
  @Comp.rec pqAtomicSig _ _ pqAtomicOps pqPrimIface
    (fun _ _ _ => List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag))
    (fun e cs => chkEM cs (emRec e))
    (fun _ _ fc fk cs => cmBind (fc cs) fk)
    (fun b _ _ fc fd cs => cmBind3 (chkEM cs (emRec b)) fc fd)
    (fun e _ _ fn fs cs => cmBind3 (chkEM cs (emRec e)) fn fs)
    (fun e _ _ fl fr cs => cmBind3 (chkEM cs (emRec e)) fl fr)
    (fun s e cs => match chkEM cs (emRec e) with
      | some (sc, d, r) => some (sampIdxCap s + sc, d, r)
      | none => none)
    (fun _ e cs => chkEM cs (emRec e))
    (fun _ e _ fb cs => match cs with
      | .hCap :: cs' => cmBindMul (chkEM cs' (emRec e)) fb
      | _ => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ ff cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) ff
      | [] => none)
    (fun _ l _ mk fp cs => match cs with
      | _ :: cs' => cmBind3 (chkEM cs' (emRec l)) fp (fun cs2 => chkEM cs2 (emRec mk))
      | [] => none)
    (fun _ l z _ ff cs => match cs with
      | .hCap :: cs' => cmBind3Mul (chkEM cs' (emRec l)) (fun cs1 => chkEM cs1 (emRec z)) ff
      | _ => none)
    Γ t c

private noncomputable def cmRecL {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag) :=
  @Comp.rec pqSig _ _ pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface
    (fun _ _ _ => List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag))
    (fun e cs => chkEM cs (emRec e))
    (fun _ _ fc fk cs => cmBind (fc cs) fk)
    (fun b _ _ fc fd cs => cmBind3 (chkEM cs (emRec b)) fc fd)
    (fun e _ _ fn fs cs => cmBind3 (chkEM cs (emRec e)) fn fs)
    (fun e _ _ fl fr cs => cmBind3 (chkEM cs (emRec e)) fl fr)
    (fun s _ cs => some (legSampCap s, 0, cs))
    (fun g e cs => legPrimMeta g e cs)
    (fun _ e _ fb cs => match cs with
      | .hCap :: cs' => cmBindMul (chkEM cs' (emRec e)) fb
      | _ => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ fp cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) fp
      | [] => none)
    (fun _ l _ ff cs => match cs with
      | _ :: cs' => cmBind (chkEM cs' (emRec l)) ff
      | [] => none)
    (fun _ l _ mk fp cs => match cs with
      | _ :: cs' => cmBind3 (chkEM cs' (emRec l)) fp (fun cs2 => chkEM cs2 (emRec mk))
      | [] => none)
    (fun _ l z _ ff cs => match cs with
      | .hCap :: cs' => cmBind3Mul (chkEM cs' (emRec l)) (fun cs1 => chkEM cs1 (emRec z)) ff
      | _ => none)
    Γ t c

private theorem chkEM_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ t) {cs rest : List LoopCapTag} {sc d : ℕ}
    (h : chkEM cs (emRec e) = some (sc, d, rest)) :
    exprLNOk (eraseLoopsE e) = true ∧ sumCapsExpr (eraseLoopsE e) = sc ∧
      chkE cs (eraseLoopsE e) = some (d, rest) := by
  rw [emRec_atom_eq] at h
  dsimp only [chkEM, chkE] at h ⊢
  split at h
  · rename_i hc; cases h
    simp only [Bool.and_eq_true] at hc
    simp only [hc.1.2, hc.2, Bool.and_self, ↓reduceIte]
    exact ⟨hc.1.1, trivial, trivial⟩
  · cases h

private theorem cmBind_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBind a k = some (sc, d, rest)) :
    ∃ sa da cs1 sb db, a = some (sa, da, cs1) ∧ k cs1 = some (sb, db, rest) ∧ sc = sa + sb ∧ d = da + db := by
  dsimp only [cmBind] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases hk : k cs1 with _ | ⟨sb, db, cs2⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨sa, da, cs1, sb, db, rfl, hk, rfl, rfl⟩

private theorem cmBind3_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBind3 a k1 k2 = some (sc, d, rest)) :
    ∃ sa da cs1 sb db cs2 sc0 dc,
      a = some (sa, da, cs1) ∧ k1 cs1 = some (sb, db, cs2) ∧ k2 cs2 = some (sc0, dc, rest) ∧
      sc = sa + sb + sc0 ∧ d = da + db + dc := by
  dsimp only [cmBind3] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases h1 : k1 cs1 with _ | ⟨sb, db, cs2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; dsimp only at h
    rcases h2 : k2 cs2 with _ | ⟨sc0, dc, cs3⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact ⟨sa, da, cs1, sb, db, cs2, sc0, dc, rfl, h1, h2, rfl, rfl⟩

private theorem cmBindMul_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBindMul a k = some (sc, d, rest)) :
    ∃ sa da cs1 sb db, a = some (sa, da, cs1) ∧ k cs1 = some (sb, db, rest) ∧ sc = sa + sb ∧ d = da + 330 * db := by
  dsimp only [cmBindMul] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases hk : k cs1 with _ | ⟨sb, db, cs2⟩
  · rw [hk] at h; cases h
  · rw [hk] at h; cases h; exact ⟨sa, da, cs1, sb, db, rfl, hk, rfl, rfl⟩

private theorem cmBind3Mul_eq_some {a : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)} {sc d : ℕ} {rest : List LoopCapTag}
    (h : cmBind3Mul a k1 k2 = some (sc, d, rest)) :
    ∃ sa da cs1 sb db cs2 sc0 dc,
      a = some (sa, da, cs1) ∧ k1 cs1 = some (sb, db, cs2) ∧ k2 cs2 = some (sc0, dc, rest) ∧
      sc = sa + sb + sc0 ∧ d = da + db + 330 * dc := by
  dsimp only [cmBind3Mul] at h
  rcases a with _ | ⟨sa, da, cs1⟩; · cases h
  dsimp only at h
  rcases h1 : k1 cs1 with _ | ⟨sb, db, cs2⟩
  · rw [h1] at h; cases h
  · rw [h1] at h; dsimp only at h
    rcases h2 : k2 cs2 with _ | ⟨sc0, dc, cs3⟩
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact ⟨sa, da, cs1, sb, db, cs2, sc0, dc, rfl, h1, h2, rfl, rfl⟩

private theorem cmBind_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (hk : ∀ cs, k1 cs = k2 cs) : cmBind a1 k1 = cmBind a2 k2 := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  simp only [cmBind, hk cs1]

private theorem cmBind3_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k1' k2 k2' : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (h1 : ∀ cs, k1 cs = k1' cs) (h2 : ∀ cs, k2 cs = k2' cs) :
    cmBind3 a1 k1 k2 = cmBind3 a2 k1' k2' := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  dsimp only [cmBind3]; rw [h1 cs1]
  rcases k1' cs1 with _ | ⟨_, _, cs2⟩; · rfl
  dsimp only; rw [h2 cs2]

private theorem cmBindMul_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k2 : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (hk : ∀ cs, k1 cs = k2 cs) : cmBindMul a1 k1 = cmBindMul a2 k2 := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  simp only [cmBindMul, hk cs1]

private theorem cmBind3Mul_congr {a1 a2 : Option (ℕ × ℕ × List LoopCapTag)}
    {k1 k1' k2 k2' : List LoopCapTag → Option (ℕ × ℕ × List LoopCapTag)}
    (ha : a1 = a2) (h1 : ∀ cs, k1 cs = k1' cs) (h2 : ∀ cs, k2 cs = k2' cs) :
    cmBind3Mul a1 k1 k2 = cmBind3Mul a2 k1' k2' := by
  rw [ha]; rcases a2 with _ | ⟨_, _, cs1⟩; · rfl
  dsimp only [cmBind3Mul]; rw [h1 cs1]
  rcases k1' cs1 with _ | ⟨_, _, cs2⟩; · rfl
  dsimp only; rw [h2 cs2]

private theorem cmRecA_sound {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) {cs rest : List LoopCapTag} {sc d : ℕ}
    (h : cmRecA c cs = some (sc, d, rest)) :
    compLNOk (pqPrimToSigDdhC (eraseLoopsC c)) = true ∧
    sumCapsComp (pqPrimToSigDdhC (eraseLoopsC c)) = sc ∧
    compMetaOk cs (eraseLoopsC c) = some (d, rest) := by
  induction c generalizing cs rest sc d with
  | ret e | query _ e =>
    obtain ⟨h1, h2, h3⟩ := chkEM_sound e h
    exact ⟨h1, h2, h3⟩
  | sample s e =>
    change (match chkEM cs (emRec e) with | some (sc, d, r) => some (sampIdxCap s + sc, d, r) | none => none) = _ at h
    rcases he : chkEM cs (emRec e) with _ | ⟨sc0, d0, r0⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h
      obtain ⟨h1, h2, h3⟩ := chkEM_sound e he
      exact ⟨h1, by simp only [eraseLoopsC, pqPrimToSigDdhC, sumCapsComp, h2], h3⟩
  | bind c k ihc ihk =>
    change cmBind (cmRecA c cs) (cmRecA k) = _ at h
    obtain ⟨sa, da, cs1, sb, db, hc, hk, rfl, rfl⟩ := cmBind_eq_some h
    obtain ⟨l1, s1, m1⟩ := ihc hc; obtain ⟨l2, s2, m2⟩ := ihk hk
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l1, l2, s1, s2, m1,
      Option.bind_some, m2, Option.map_some, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | ite b c d0 ihc ihd | caseOpt b c d0 ihc ihd | caseSum b c d0 ihc ihd =>
    change cmBind3 (chkEM cs (emRec b)) (cmRecA c) (cmRecA d0) = _ at h
    obtain ⟨sa, da, cs1, sb, db, cs2, sc0, dc, hb, hc, hd, rfl, rfl⟩ := cmBind3_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound b hb
    obtain ⟨l1, s1, m1⟩ := ihc hc; obtain ⟨l2, s2, m2⟩ := ihd hd
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, l2, s0, s1, s2,
      m0, Option.bind_some, m1, m2, Option.map_some, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | iter _ e b ihb =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    cases t0 <;> try cases h
    change cmBindMul (chkEM cs' (emRec e)) (cmRecA b) = _ at h
    obtain ⟨sa, da, cs1, sb, db, he, hb, rfl, rfl⟩ := cmBindMul_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound e he; obtain ⟨l1, s1, m1⟩ := ihb hb
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, s0, s1,
      m0, Option.bind_some, m1, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | findM _ l p ihp | anyM _ l p ihp | mapM _ l p ihp =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    change cmBind (chkEM cs' (emRec l)) (cmRecA p) = _ at h
    obtain ⟨sa, da, cs1, sb, db, hl, hp, rfl, rfl⟩ := cmBind_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound l hl; obtain ⟨l1, s1, m1⟩ := ihp hp
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, s0, s1,
      m0, Option.bind_some, m1, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | consumeFirstM _ l p mk ihp =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    change cmBind3 (chkEM cs' (emRec l)) (cmRecA p) (fun cs2 => chkEM cs2 (emRec mk)) = _ at h
    obtain ⟨sa, da, cs1, sb, db, cs2, sc0, dc, hl, hp, hm, rfl, rfl⟩ := cmBind3_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound l hl
    obtain ⟨l1, s1, m1⟩ := ihp hp
    obtain ⟨l2, s2, m2⟩ := chkEM_sound mk hm
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, l2, s0, s1, s2,
      m0, Option.bind_some, m1, m2, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩
  | foldM _ l z f ihf =>
    rcases cs with _ | ⟨t0, cs'⟩; · cases h
    cases t0 <;> try cases h
    change cmBind3Mul (chkEM cs' (emRec l)) (fun cs1 => chkEM cs1 (emRec z)) (cmRecA f) = _ at h
    obtain ⟨sa, da, cs1, sb, db, cs2, sc0, dc, hl, hz, hf, rfl, rfl⟩ := cmBind3Mul_eq_some h
    obtain ⟨l0, s0, m0⟩ := chkEM_sound l hl
    obtain ⟨l1, s1, m1⟩ := chkEM_sound z hz
    obtain ⟨l2, s2, m2⟩ := ihf hf
    simp only [eraseLoopsC, pqPrimToSigDdhC, compLNOk, sumCapsComp, compMetaOk, l0, l1, l2, s0, s1, s2,
      m0, Option.bind_some, m1, m2, Option.map_some, Nat.zero_add, Bool.and_true]
    exact ⟨trivial, trivial, trivial⟩

private theorem cmRecA_rename {Γ Δ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (r : ∀ {a}, Var Γ a → Var Δ a) (c : Comp pqAtomicOps pqPrimIface Γ t) (cs : List LoopCapTag) :
    cmRecA (compRename r c) cs = cmRecA c cs := by
  induction c generalizing Δ cs with
  | ret e | query _ e => exact congrArg (chkEM cs) (emRec_rename r e)
  | sample s e =>
    change (match chkEM cs (emRec (exprRename r e)) with | some (sc, d, r0) => some (sampIdxCap s + sc, d, r0) | none => none) = _
    rw [emRec_rename]; rfl
  | bind _ _ ihc ihk => exact cmBind_congr (ihc _ cs) (fun cs1 => ihk _ cs1)
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    exact cmBind3_congr (congrArg (chkEM cs) (emRec_rename r b)) (fun cs1 => ihc _ cs1) (fun cs2 => ihd _ cs2)
  | iter _ e _ ihb =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBindMul_congr (congrArg (chkEM cs') (emRec_rename r e)) (fun cs1 => ihb _ cs1)
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind_congr (congrArg (chkEM cs') (emRec_rename r l)) (fun cs1 => ihp _ cs1)
  | consumeFirstM _ l _ mk ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind3_congr (congrArg (chkEM cs') (emRec_rename r l)) (fun cs1 => ihp _ cs1)
      (fun cs2 => congrArg (chkEM cs2) (emRec_rename _ mk))
  | foldM _ l z _ ihf =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBind3Mul_congr (congrArg (chkEM cs') (emRec_rename r l))
      (fun cs1 => congrArg (chkEM cs1) (emRec_rename r z)) (fun cs2 => ihf _ cs2)

private theorem cmRecA_mapComp {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) (cs : List LoopCapTag) :
    cmRecA (mapComp tlPrimKeyInd c) cs = cmRecL c cs := by
  induction c generalizing cs with
  | ret e => exact congrArg (chkEM cs) (emRec_mapExpr e)
  | sample s _ => cases s <;> rfl
  | query g e =>
    cases g <;> first
      | exact congrArg (chkEM cs) (emRec_mapExpr e)
      | rfl
  | bind _ _ ihc ihk => exact cmBind_congr (ihc cs) ihk
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    exact cmBind3_congr (congrArg (chkEM cs) (emRec_mapExpr b)) ihc ihd
  | iter _ e _ ihb =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBindMul_congr (congrArg (chkEM cs') (emRec_mapExpr e)) ihb
  | findM _ l _ ihp | anyM _ l _ ihp | mapM _ l _ ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind_congr (congrArg (chkEM cs') (emRec_mapExpr l)) ihp
  | consumeFirstM _ l _ mk ihp =>
    rcases cs with _ | ⟨_, cs'⟩; · rfl
    exact cmBind3_congr (congrArg (chkEM cs') (emRec_mapExpr l)) ihp
      (fun cs2 => congrArg (chkEM cs2) (emRec_mapExpr mk))
  | foldM _ l z _ ihf =>
    rcases cs with _ | ⟨t0, cs'⟩; · rfl
    cases t0 <;> try rfl
    exact cmBind3Mul_congr (congrArg (chkEM cs') (emRec_mapExpr l))
      (fun cs1 => congrArg (chkEM cs1) (emRec_mapExpr z)) ihf

private def kiOkMetaFast (cs : List LoopCapTag) (r : Option (ℕ × ℕ × List LoopCapTag)) : Bool :=
  cs.all isKiCapTag && decide (cs.length ≤ 27) &&
    match r with
    | some (sc, d, []) => decide (sc ≤ 1000000) && decide (d ≤ 40000)
    | _ => false

private theorem kiOkMeta_of_fast {Γ : List (Ty pqAtomicSig)} {t : Ty pqAtomicSig}
    (cs : List LoopCapTag) (c : Comp pqAtomicOps pqPrimIface Γ t)
    (h : kiOkMetaFast cs (cmRecA c cs) = true) : kiOkMeta cs c = true := by
  dsimp only [kiOkMetaFast] at h
  cases hr : cmRecA c cs with
  | none => rw [hr] at h; simp at h
  | some r =>
    rcases r with ⟨sc, d, rest⟩
    cases rest with
    | cons _ _ => rw [hr] at h; simp at h
    | nil =>
      rw [hr] at h
      simp only [Bool.and_eq_true] at h
      obtain ⟨l1, s1, m1⟩ := cmRecA_sound c hr
      simp only [kiOkMeta, l1, s1, m1, h.1.1, h.1.2, h.2.1, h.2.2, Bool.and_true]

private theorem cmRecA_bind_fn {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (c : Comp pqAtomicOps pqPrimIface Γ t) (k : Comp pqAtomicOps pqPrimIface (t :: Γ) u) :
    cmRecA (.bind c k) = fun cs => cmBind (cmRecA c cs) (cmRecA k) := rfl

private theorem cmRecA_caseOpt_fn {Γ : List (Ty pqAtomicSig)} {t u : Ty pqAtomicSig}
    (e : Expr pqAtomicOps Γ (.opt t)) (n : Comp pqAtomicOps pqPrimIface Γ u)
    (s : Comp pqAtomicOps pqPrimIface (t :: Γ) u) :
    cmRecA (.caseOpt e n s) = fun cs => cmBind3 (chkEM cs (emRec e)) (cmRecA n) (cmRecA s) := rfl

private theorem cmRecA_mapComp_fn {Γ : List (Ty pqSig)} {t : Ty pqSig}
    (c : Comp pqxdhOps _root_.SignalPqxdh.LegacyCosted.pqPrimIface Γ t) :
    cmRecA (mapComp tlPrimKeyInd c) = cmRecL c := funext (cmRecA_mapComp c)

private theorem cmRecA_runAt2_fn {Γ : List (Ty pqAtomicSig)} {a b t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b)
    (c : Comp pqAtomicOps pqPrimIface [a, b] t) :
    cmRecA (runAt2 e1 e2 c) =
      fun cs => cmBind (chkEM cs (emRec e2)) fun cs1 =>
        cmBind (chkEM cs1 (emRec e1)) fun cs2 => cmRecA c cs2 :=
  funext fun cs => by
    unfold runAt2
    exact cmBind_congr rfl fun cs1 =>
      cmBind_congr (congrArg (chkEM cs1) (emRec_rename _ e1)) fun cs2 => cmRecA_rename _ c cs2

private theorem cmRecA_runAt5_fn {Γ : List (Ty pqAtomicSig)} {a b c d e t : Ty pqAtomicSig}
    (e1 : Expr pqAtomicOps Γ a) (e2 : Expr pqAtomicOps Γ b) (e3 : Expr pqAtomicOps Γ c)
    (e4 : Expr pqAtomicOps Γ d) (e5 : Expr pqAtomicOps Γ e)
    (body : Comp pqAtomicOps pqPrimIface [a, b, c, d, e] t) :
    cmRecA (runAt5 e1 e2 e3 e4 e5 body) =
      fun cs => cmBind (chkEM cs (emRec e5)) fun cs1 =>
      cmBind (chkEM cs1 (emRec e4)) fun cs2 =>
      cmBind (chkEM cs2 (emRec e3)) fun cs3 =>
      cmBind (chkEM cs3 (emRec e2)) fun cs4 =>
      cmBind (chkEM cs4 (emRec e1)) fun cs5 => cmRecA body cs5 :=
  funext fun cs => by
    unfold runAt5
    exact cmBind_congr rfl fun cs1 =>
      cmBind_congr (congrArg (chkEM cs1) (emRec_rename _ e4)) fun cs2 =>
      cmBind_congr (congrArg (chkEM cs2) (emRec_rename _ e3)) fun cs3 =>
      cmBind_congr (congrArg (chkEM cs3) (emRec_rename _ e2)) fun cs4 =>
      cmBind_congr (congrArg (chkEM cs4) (emRec_rename _ e1)) fun cs5 =>
      cmRecA_rename _ body cs5

end FastMetaRec

theorem ok_accPost_meta (opk : Bool) :
    kiOkMeta (csAccPost opk) (accArmPost2G kiS0 0 0 opk) = true := by
  refine kiOkMeta_of_fast _ _ ?_
  unfold accArmPost2G
  simp only [cmRecA_bind_fn, cmRecA_caseOpt_fn, cmRecA_runAt2_fn, cmRecA_runAt5_fn, cmRecA_mapComp_fn]
  cases opk
  · as_aux_lemma => kernel_rfl
  · as_aux_lemma => kernel_rfl

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiV2ShcrOkCertsD2
