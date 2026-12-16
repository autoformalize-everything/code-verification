/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineTblBnd  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.BitCopy  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.SpqrAssemble  -- proof-setup: allow-public-import

/-! # Shared proof automation for `Inline*` modules (`AutoCompileMiscInline`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr RAMCond Fits natFieldBits)
open _root_.ReductionDsl (Sig Ty Ops bits)
open RamLib.Spec (BlockAt)
open DescBits (natToBits_length_le_iff)
open Interface (numRegs)
open Prims (execs SafeAll)
open Compose (FinPost)
open CodeSize (fmax wideBits wideSum wideSum_append wideSum_cons)
open CodeSizeCompile (SmallF SmallP smallP_append instrFieldsLe_of_smallF wideSum_of_smallP
  wideBits_const fin_le GenW)
open AutoCompileMiscCore (blk_cast blk_r proveByOmega?)
open MacroExtDet (DetB det_straight)
open MacroWord.Nav (fits_mono)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open Templates.BitCopy (fits_two_pow_le)
open Templates.SpqrAssemble (iteCode iteCode_length)

section SmallWideLemmas
theorem smallP_nil {N : Nat} : SmallP N [] := trivial
theorem smallP_cons_mk {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)}
    (hi : SmallF N i) (hp : SmallP N p) : SmallP N (i :: p) := ⟨hi, hp⟩
theorem smallP_append_mk {N : Nat} {a b : List (RAMInstr numRegs)}
    (ha : SmallP N a) (hb : SmallP N b) : SmallP N (a ++ b) := smallP_append.mpr ⟨ha, hb⟩

theorem smallP_iteCode {N o : Nat} (c : RAMCond numRegs) {e t : List (RAMInstr numRegs)}
    (he : SmallP N e) (ht : SmallP N t) (h1 : o + e.length + 2 ≤ N)
    (h2 : o + (e.length + 2 + t.length) ≤ N) : SmallP N (iteCode c e t o) := by
  simp only [iteCode, SmallP, SmallF, smallP_append]; exact ⟨h1, he, h2, ht⟩

theorem wideSum_nil_zero (N : Nat) : wideSum N ([] : List (RAMInstr numRegs)) = 0 := rfl

theorem wideBits_zero_of_smallF {N : Nat} (hN : 15 ≤ N) {i : RAMInstr numRegs} (hi : SmallF N i) :
    wideBits N i = 0 := CodeSize.wideBits_eq_zero (instrFieldsLe_of_smallF hN hi)

theorem wideSum_append_zero_left {N : Nat} {a b : List (RAMInstr numRegs)} {kb : Nat}
    (ha : wideSum N a = 0) (hb : wideSum N b ≤ kb) : wideSum N (a ++ b) ≤ kb := by
  rw [wideSum_append, ha, Nat.zero_add]; exact hb
theorem wideSum_append_zero_right {N : Nat} {a b : List (RAMInstr numRegs)} {ka : Nat}
    (ha : wideSum N a ≤ ka) (hb : wideSum N b = 0) : wideSum N (a ++ b) ≤ ka := by
  rw [wideSum_append, hb, Nat.add_zero]; exact ha
theorem wideSum_append_zero_both {N : Nat} {a b : List (RAMInstr numRegs)}
    (ha : wideSum N a = 0) (hb : wideSum N b = 0) : wideSum N (a ++ b) = 0 := by
  rw [wideSum_append, ha, hb]
theorem wideSum_append_le {N : Nat} {a b : List (RAMInstr numRegs)} {ka kb : Nat}
    (ha : wideSum N a ≤ ka) (hb : wideSum N b ≤ kb) : wideSum N (a ++ b) ≤ ka + kb := by
  rw [wideSum_append]; exact Nat.add_le_add ha hb

theorem wideSum_cons_zero_head {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)} {kp : Nat}
    (hi : wideBits N i = 0) (hp : wideSum N p ≤ kp) : wideSum N (i :: p) ≤ kp := by
  rw [wideSum_cons, hi, Nat.zero_add]; exact hp
theorem wideSum_cons_zero_tail {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)} {ki : Nat}
    (hi : wideBits N i ≤ ki) (hp : wideSum N p = 0) : wideSum N (i :: p) ≤ ki := by
  rw [wideSum_cons, hp, Nat.add_zero]; exact hi
theorem wideSum_cons_zero_both {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)}
    (hi : wideBits N i = 0) (hp : wideSum N p = 0) : wideSum N (i :: p) = 0 := by
  rw [wideSum_cons, hi, hp]
theorem wideSum_cons_le {N : Nat} {i : RAMInstr numRegs} {p : List (RAMInstr numRegs)} {ki kp : Nat}
    (hi : wideBits N i ≤ ki) (hp : wideSum N p ≤ kp) : wideSum N (i :: p) ≤ ki + kp := by
  rw [wideSum_cons]; exact Nat.add_le_add hi hp

theorem wideSum_iteCode_eq {N o : Nat} (hN : 15 ≤ N) {c : RAMCond numRegs} {e t : List (RAMInstr numRegs)}
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) = wideSum N e + wideSum N t := by
  have hb0 : wideBits N (RAMInstr.branch c (o + e.length + 2)) = 0 := wideBits_zero_of_smallF hN h1
  have hj0 : wideBits N (RAMInstr.jump (o + (e.length + 2 + t.length))) = 0 := wideBits_zero_of_smallF hN h2
  rw [iteCode, wideSum_cons, hb0, Nat.zero_add, wideSum_append, wideSum_cons, hj0, Nat.zero_add]

theorem wideSum_iteCode_zero_both {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} (he : wideSum N e = 0) (ht : wideSum N t = 0)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) = 0 := by rw [wideSum_iteCode_eq hN h1 h2, he, ht]
theorem wideSum_iteCode_zero_left {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {kt : Nat} (he : wideSum N e = 0) (ht : wideSum N t ≤ kt)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) ≤ kt := by rw [wideSum_iteCode_eq hN h1 h2, he, Nat.zero_add]; exact ht
theorem wideSum_iteCode_zero_right {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {ke : Nat} (he : wideSum N e ≤ ke) (ht : wideSum N t = 0)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) ≤ ke := by rw [wideSum_iteCode_eq hN h1 h2, ht, Nat.add_zero]; exact he
theorem wideSum_iteCode_le {N o : Nat} (hN : 15 ≤ N) (c : RAMCond numRegs)
    {e t : List (RAMInstr numRegs)} {ke kt : Nat} (he : wideSum N e ≤ ke) (ht : wideSum N t ≤ kt)
    (h1 : o + e.length + 2 ≤ N) (h2 : o + (e.length + 2 + t.length) ≤ N) :
    wideSum N (iteCode c e t o) ≤ ke + kt := by rw [wideSum_iteCode_eq hN h1 h2]; exact Nat.add_le_add he ht

theorem wideBits_const_le_of_lt {N m : Nat} (hN : 15 ≤ N) (d : Fin numRegs) {v : Nat}
    (hv : v < 2 ^ m) : wideBits N (.const d v : RAMInstr numRegs) ≤ 2 * m + 2 := by
  have hd : d.val ≤ N := fin_le hN d; unfold wideBits; split
  · exact Nat.zero_le _
  · rename_i h; simp only [fmax] at h ⊢; rw [show max d.val v = v by omega]
    unfold natFieldBits; have := (natToBits_length_le_iff v m).mpr hv; omega

theorem wideBits_const_le_of_ble {N m : Nat} (hN : 15 ≤ N) (d : Fin numRegs) {v : Nat}
    (hv : Nat.ble (v + 1) (2 ^ m) = true) : wideBits N (.const d v : RAMInstr numRegs) ≤ 2 * m + 2 :=
  wideBits_const_le_of_lt hN d (Nat.le_of_ble_eq_true hv)

theorem wideSum_le_of_eq_zero {N : Nat} {p : List (RAMInstr numRegs)} (K : Nat)
    (h : wideSum N p = 0) : wideSum N p ≤ K := h ▸ Nat.zero_le K
theorem le_of_eq_nat {a b N : Nat} (heq : a = b) (hb : b ≤ N) : a ≤ N := heq ▸ hb
theorem le_of_eq_add_le {e base k M N : Nat} (heq : e = base + k) (hM : base + M ≤ N) (hk : k ≤ M) :
    e ≤ N := by rw [heq]; omega
theorem add_zero_le_of_le {x N : Nat} (h : x ≤ N) : x + 0 ≤ N := h
theorem eq_add_of_eq_add_eq {a b base ka kb kc : Nat} (ha : a = base + ka) (hb : b = kb)
    (hc : ka + kb = kc) : a + b = base + kc := by omega
theorem eq_add_of_eq_eq_add {a b base ka kb kc : Nat} (ha : a = ka) (hb : b = base + kb)
    (hc : ka + kb = kc) : a + b = base + kc := by omega
theorem eq_add_const_of_eq {a b ka kb kc : Nat} (ha : a = ka) (hb : b = kb)
    (hc : ka + kb = kc) : a + b = kc := by omega
theorem length_nil_eq (α : Type) : ([] : List α).length = 0 := rfl
theorem length_cons_eq {α : Type} (x : α) {xs : List α} {n m : Nat} (h : xs.length = n)
    (hm : n + 1 = m) : (x :: xs).length = m := by simp [h, hm]
theorem length_append_eq {α : Type} {a b : List α} {na nb nc : Nat} (ha : a.length = na)
    (hb : b.length = nb) (hc : na + nb = nc) : (a ++ b).length = nc := by simp [ha, hb, hc]
theorem length_iteCode_eq (c : RAMCond numRegs) {e t : List (RAMInstr numRegs)} (o : Nat)
    {ne nt nc : Nat} (he : e.length = ne) (ht : t.length = nt) (hc : ne + 2 + nt = nc) :
    (iteCode c e t o).length = nc := by rw [iteCode_length, he, ht, hc]
theorem pin_sp (N : Nat) (p : List (RAMInstr numRegs)) (h : SmallP N p) : SmallP N p := h
theorem pin_ws_zero (N : Nat) (p : List (RAMInstr numRegs)) (h : wideSum N p = 0) : wideSum N p = 0 := h
theorem pin_ws_le (N : Nat) (p : List (RAMInstr numRegs)) (b : Nat) (h : wideSum N p ≤ b) : wideSum N p ≤ b := h
theorem pin_len {α : Type} (p : List α) (n : Nat) (h : p.length = n) : p.length = n := h
end SmallWideLemmas

section SmallWideTactics
open Lean Meta Elab Tactic

meta structure BoundCtx where
  nExpr : Expr
  constBound : Nat := 0
  constProof : Option Expr := none
  h15 : Option Expr := none
  baseBounds : Std.HashMap Expr (Nat × Expr) := {}
  extraLemmas : Array Name := #[]

meta structure WalkState where
  lenCache : Std.HashMap Expr (Nat × Expr) := {}
  spCache : Std.HashMap Expr Expr := {}
  wsCache : Std.HashMap Expr (Option Expr × Expr) := {}
  natLeCache : Std.HashMap Nat Expr := {}

meta def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if let some n := e.rawNatLit? then return some n
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := e.appFn!.appArg!.rawNatLit? then return some n
  if !e.hasFVar && !e.hasMVar then
    try
      if ← isDefEq (← inferType e) (mkConst ``Nat) then
        if let some n := (← whnf e).rawNatLit? then return some n
    catch _ => pure ()
  return none

meta def mkNatLitLeProof (k M : Nat) : MetaM Expr :=
  return mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatLit k) (mkNatLit M) (← mkEqRefl (mkConst ``true))

meta def mkNatLitBlePowProof (_vExpr : Expr) (_m : Nat) : MetaM Expr := mkEqRefl (mkConst ``true)

meta def parseLe? (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``LE.le 4 then
    if ← isDefEq ty.appFn!.appFn!.appFn!.appArg! (mkConst ``Nat) then
      return some (ty.appFn!.appArg!, ty.appArg!)
  return none

meta def buildBoundCtx (nExpr : Expr) (extraLemmas : Array Name) : MetaM BoundCtx := do
  let mut ctx : BoundCtx := { nExpr, extraLemmas }
  let mut varLower : Std.HashMap Expr (Nat × Expr) := {}
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let some (lhs, rhs) ← parseLe? (← instantiateMVars decl.type) | continue
    let fvar := decl.toExpr
    if ← isDefEq rhs nExpr then
      if let some c ← evalNatLit? lhs then
        if c == 15 && ctx.h15.isNone then ctx := { ctx with h15 := some fvar }
        if c > ctx.constBound then ctx := { ctx with constBound := c, constProof := some fvar }
      else
        let lhs' ← whnfR lhs
        if lhs'.isAppOfArity ``HAdd.hAdd 6 then
          let a := lhs'.appFn!.appArg!; let b := lhs'.appArg!
          if let some m ← evalNatLit? b then
            if m ≥ (ctx.baseBounds[a]?.map (·.1) |>.getD 0) then
              ctx := { ctx with baseBounds := ctx.baseBounds.insert a (m, fvar) }
          else if let some m ← evalNatLit? a then
            if m ≥ (ctx.baseBounds[b]?.map (·.1) |>.getD 0) then
              let p ← mkAppM ``le_of_eq_nat #[← mkAppM ``Nat.add_comm #[b, a], fvar]
              ctx := { ctx with baseBounds := ctx.baseBounds.insert b (m, p) }
        else if !ctx.baseBounds.contains lhs then
          ctx := { ctx with baseBounds := ctx.baseBounds.insert lhs (0, ← mkAppM ``add_zero_le_of_le #[fvar]) }
    else if let some c ← evalNatLit? lhs then
      if c > (varLower[rhs]?.map (·.1) |>.getD 0) then varLower := varLower.insert rhs (c, fvar)
  for (v, (c, hcv)) in varLower.toList do
    if let some (_, hvN) := ctx.baseBounds[v]? then
      if c > ctx.constBound then
        let some (vPlusM, _) ← parseLe? (← inferType hvN) | continue
        let hCN ← mkAppM ``Nat.le_trans #[hcv, ← mkAppM ``Nat.le_trans #[← mkAppM ``Nat.le_add_right #[v, vPlusM.appArg!], hvN]]
        ctx := { ctx with constBound := c, constProof := some hCN }
  if ctx.h15.isNone then
    if let some cp := ctx.constProof then
      if ctx.constBound ≥ 15 then
        let h15 ← if ctx.constBound == 15 then pure cp else mkAppM ``Nat.le_trans #[← mkNatLitLeProof 15 ctx.constBound, cp]
        ctx := { ctx with h15 := some h15 }
  return ctx

meta def isUnfoldableProg (p : Expr) : MetaM Bool := do
  let some name := p.getAppFn.constName? | return false
  if name ∈ [``List.nil, ``List.cons, ``List.append, ``HAppend.hAppend, ``iteCode, ``List.replicate] then return false
  let some (.defnInfo _) := (← getEnv).find? name | return false
  return true

meta partial def proveLength (p : Expr) : StateRefT WalkState TermElabM (Nat × Expr) := do
  let p := (← instantiateMVars p).headBeta
  if let some res := (← get).lenCache[p]? then return res
  let res ← do
    if p.isAppOfArity ``List.nil 1 then pure (0, mkApp (mkConst ``length_nil_eq) p.appArg!)
    else if p.isAppOfArity ``List.cons 3 then
      let (nr, pr) ← proveLength p.appArg!; let m := nr + 1
      pure (m, ← mkAppM ``length_cons_eq #[p.appFn!.appArg!, pr, ← mkEqRefl (mkNatLit m)])
    else if p.isAppOfArity ``HAppend.hAppend 6 || p.isAppOfArity ``List.append 3 then
      let (na, pa) ← proveLength p.appFn!.appArg!; let (nb, pb) ← proveLength p.appArg!; let nc := na + nb
      pure (nc, ← mkAppM ``length_append_eq #[pa, pb, ← mkEqRefl (mkNatLit nc)])
    else if p.isAppOfArity ``iteCode 4 then
      let (ne, pe) ← proveLength p.appFn!.appFn!.appArg!; let (nt, pt) ← proveLength p.appFn!.appArg!
      let nc := ne + 2 + nt
      pure (nc, ← mkAppM ``length_iteCode_eq #[p.appFn!.appFn!.appFn!.appArg!, p.appArg!, pe, pt, ← mkEqRefl (mkNatLit nc)])
    else if p.isLet then
      let (n, pf') ← proveLength (p.letBody!.instantiate1 p.letValue!)
      pure (n, ← mkAppM ``pin_len #[p, mkNatLit n, pf'])
    else if ← isUnfoldableProg p then
      let some p' ← unfoldDefinition? p | throwError "proveLength: cannot unfold {p}"
      let (n, pf') ← proveLength p'
      pure (n, ← mkAppM ``pin_len #[p, mkNatLit n, pf'])
    else
      let p' ← whnfR p
      if p' != p then let (n, pf') ← proveLength p'; pure (n, ← mkAppM ``pin_len #[p, mkNatLit n, pf'])
      else throwError "proveLength: unsupported program {p}"
  modify fun s => { s with lenCache := s.lenCache.insert p res }
  return res

meta partial def decomposeLinear (e : Expr) :
    StateRefT WalkState TermElabM (Option (Option Expr × Nat × Expr)) := do
  let e ← instantiateMVars e
  if let some k ← evalNatLit? e then
    return some (none, k, ← mkExpectedTypeHint (← mkEqRefl (mkNatLit k)) (← mkEq e (mkNatLit k)))
  if e.isAppOfArity ``List.length 2 then
    try let (n, pf) ← proveLength e.appArg!; return some (none, n, pf) catch _ => return none
  if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``Nat.add 2 then
    match ← decomposeLinear e.appFn!.appArg!, ← decomposeLinear e.appArg! with
    | some (none, ka, pa), some (none, kb, pb) =>
      let kc := ka + kb; return some (none, kc, ← mkAppM ``eq_add_const_of_eq #[pa, pb, ← mkEqRefl (mkNatLit kc)])
    | some (some base, ka, pa), some (none, kb, pb) =>
      let kc := ka + kb; return some (some base, kc, ← mkAppM ``eq_add_of_eq_add_eq #[pa, pb, ← mkEqRefl (mkNatLit kc)])
    | some (none, ka, pa), some (some base, kb, pb) =>
      let kc := ka + kb; return some (some base, kc, ← mkAppM ``eq_add_of_eq_eq_add #[pa, pb, ← mkEqRefl (mkNatLit kc)])
    | _, _ => return none
  if e.isFVar then return some (some e, 0, ← mkEqSymm (← mkAppM ``Nat.add_zero #[e]))
  return none

meta def proveLeN (ctx : BoundCtx) (v : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  let v ← instantiateMVars v
  if let some (base?, k, heq) ← decomposeLinear v then
    match base? with
    | none =>
      if let some cp := ctx.constProof then
        if k ≤ ctx.constBound then
          let hle ← match (← get).natLeCache[k]? with
            | some h => pure h
            | none =>
              let h ← if k == ctx.constBound then pure cp else mkAppM ``Nat.le_trans #[← mkNatLitLeProof k ctx.constBound, cp]
              modify fun s => { s with natLeCache := s.natLeCache.insert k h }; pure h
          if k == 0 then return some (← mkAppM ``le_of_eq_nat #[heq, ← mkAppM ``Nat.zero_le #[ctx.nExpr]])
          return some (← mkAppM ``le_of_eq_nat #[heq, hle])
    | some base =>
      if let some (M, hM) := ctx.baseBounds[base]? then
        if k ≤ M then return some (← mkAppM ``le_of_eq_add_le #[heq, hM, ← mkNatLitLeProof k M])
  proveByOmega? (← mkAppM ``LE.le #[v, ctx.nExpr])

meta def proveSmallF? (ctx : BoundCtx) (i : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  let i ← whnfR i
  let some cname := i.getAppFn.constName? | return none
  if cname ∈ [``RAMInstr.copy, ``RAMInstr.bin, ``RAMInstr.load, ``RAMInstr.store,
              ``RAMInstr.rand, ``RAMInstr.query, ``RAMInstr.halt] then return some (mkConst ``True.intro)
  let a := i.getAppArgs
  if cname == ``RAMInstr.const && a.size == 3 then return ← proveLeN ctx a[2]!
  if cname == ``RAMInstr.jump && a.size == 2 then return ← proveLeN ctx a[1]!
  if cname == ``RAMInstr.branch && a.size == 3 then return ← proveLeN ctx a[2]!
  if cname == ``RAMInstr.macro && a.size == 6 then return ← proveLeN ctx a[1]!
  proveByOmega? (← mkAppM ``SmallF #[ctx.nExpr, i])

meta def dischargePremise? (ctx : BoundCtx) (ty : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  let ty ← instantiateMVars ty
  if let some (lhs, rhs) ← parseLe? ty then
    if ← isDefEq rhs ctx.nExpr then
      if let some p ← proveLeN ctx lhs then return some p
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    if ← isDefEq decl.type ty then return some decl.toExpr
  if let some h15 := ctx.h15 then
    if ← isDefEq (← inferType h15) ty then return some h15
  proveByOmega? ty

meta def assignPropMVars (ctx : BoundCtx) (mvars : Array Expr) : StateRefT WalkState TermElabM Bool := do
  for mv in mvars do
    let mv ← instantiateMVars mv
    if mv.isMVar then
      let mty ← instantiateMVars (← inferType mv)
      if ← isProp mty then
        let some pf ← dischargePremise? ctx mty | return false
        mv.mvarId!.assign pf
  return true

meta def tryExtraSmallP? (ctx : BoundCtx) (p : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  if ctx.extraLemmas.isEmpty then return none
  let pHead := p.getAppFn.constName?; let goalTy ← mkAppM ``SmallP #[ctx.nExpr, p]
  for nm in ctx.extraLemmas do
    let s ← (Meta.saveState : MetaM _); let ws ← get
    try
      let c ← mkConstWithFreshMVarLevels nm
      let (mvars, _, concl) ← forallMetaTelescope (← inferType c)
      let matchHead := concl.isAppOfArity ``SmallP 2 && (concl.appArg!.isMVar || concl.appArg!.getAppFn.constName? == pHead)
      if matchHead then
        if ← withTransparency .reducible (isDefEq concl goalTy) then
          if ← assignPropMVars ctx mvars then
            let pf ← instantiateMVars (mkAppN c mvars)
            if !pf.hasMVar then return some pf
    catch _ => pure ()
    (s.restore : MetaM _); set ws
  return none

meta def iteBoundExprs (o e t : Expr) : MetaM (Expr × Expr) := do
  let leLen ← mkAppM ``List.length #[e]; let ltLen ← mkAppM ``List.length #[t]
  let t1 ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[o, leLen], mkNatLit 2]
  let t2 ← mkAppM ``HAdd.hAdd #[o, ← mkAppM ``HAdd.hAdd #[← mkAppM ``HAdd.hAdd #[leLen, mkNatLit 2], ltLen]]
  return (t1, t2)

meta partial def proveSmallP? (ctx : BoundCtx) (p : Expr) : StateRefT WalkState TermElabM (Option Expr) := do
  let p := (← instantiateMVars p).headBeta
  if let some pf := (← get).spCache[p]? then return some pf
  let res? ← do
    if let some pf ← tryExtraSmallP? ctx p then pure (some pf)
    else if p.isAppOfArity ``List.nil 1 then pure (some (mkApp (mkConst ``smallP_nil) ctx.nExpr))
    else if p.isAppOfArity ``List.cons 3 then
      let hd := p.appFn!.appArg!; let tl := p.appArg!
      let some ph ← proveSmallF? ctx hd | pure none
      let some pt ← proveSmallP? ctx tl | pure none
      pure (some (← mkAppOptM ``smallP_cons_mk #[some ctx.nExpr, some hd, some tl, some ph, some pt]))
    else if p.isAppOfArity ``HAppend.hAppend 6 || p.isAppOfArity ``List.append 3 then
      let some pa ← proveSmallP? ctx p.appFn!.appArg! | pure none
      let some pb ← proveSmallP? ctx p.appArg! | pure none
      pure (some (← mkAppM ``smallP_append_mk #[pa, pb]))
    else if p.isAppOfArity ``iteCode 4 then
      let c := p.appFn!.appFn!.appFn!.appArg!; let e := p.appFn!.appFn!.appArg!; let t := p.appFn!.appArg!
      let some pe ← proveSmallP? ctx e | pure none
      let some pt ← proveSmallP? ctx t | pure none
      let (t1, t2) ← iteBoundExprs p.appArg! e t
      let some h1 ← proveLeN ctx t1 | pure none
      let some h2 ← proveLeN ctx t2 | pure none
      pure (some (← mkAppM ``smallP_iteCode #[c, pe, pt, h1, h2]))
    else if p.isLet then
      let some pf' ← proveSmallP? ctx (p.letBody!.instantiate1 p.letValue!) | pure none
      pure (some (← mkAppM ``pin_sp #[ctx.nExpr, p, pf']))
    else if ← isUnfoldableProg p then
      let some p' ← unfoldDefinition? p | pure none
      let some pf' ← proveSmallP? ctx p' | pure none
      pure (some (← mkAppM ``pin_sp #[ctx.nExpr, p, pf']))
    else
      let goalTy ← mkAppM ``SmallP #[ctx.nExpr, p]
      let mut found : Option Expr := none
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if ← isDefEq decl.type goalTy then found := some decl.toExpr; break
      pure found
  if let some pf := res? then modify fun s => { s with spCache := s.spCache.insert p pf }
  return res?

meta def proveWideBits (ctx : BoundCtx) (h15 : Expr) (i : Expr) :
    StateRefT WalkState TermElabM (Option Expr × Expr) := do
  if let some sf ← proveSmallF? ctx i then
    return (none, ← mkAppOptM ``wideBits_zero_of_smallF #[some ctx.nExpr, some h15, some i, some sf])
  let i' ← whnfR i
  if i'.isAppOfArity ``RAMInstr.const 3 then
    let d := i'.appFn!.appArg!; let v := i'.appArg!
    if let some vn ← evalNatLit? v then
      let m := if vn == 0 then 1 else Nat.log2 vn + 1
      let pf ← mkAppOptM ``wideBits_const_le_of_ble #[some ctx.nExpr, some (mkNatLit m), some h15, some d, some v, some (← mkNatLitBlePowProof v m)]
      return (some (mkNatLit (2 * m + 2)), pf)
    else
      return (some (← mkAppM ``HAdd.hAdd #[← mkAppM ``HMul.hMul #[mkNatLit 2, ← mkAppM ``bits #[v]], mkNatLit 2]),
        ← mkAppM ``wideBits_const #[h15, d, v])
  throwError "widesum_auto: cannot bound non-small instruction {i}"

meta def tryExtraWideSum? (ctx : BoundCtx) (h15 : Expr) (p : Expr) :
    StateRefT WalkState TermElabM (Option (Option Expr × Expr)) := do
  if ctx.extraLemmas.isEmpty then return none
  let pHead := p.getAppFn.constName?
  let wsTarget ← mkAppM ``wideSum #[ctx.nExpr, p]; let spTarget ← mkAppM ``SmallP #[ctx.nExpr, p]
  for nm in ctx.extraLemmas do
    let s ← (Meta.saveState : MetaM _); let ws ← get
    try
      let c ← mkConstWithFreshMVarLevels nm
      let (mvars, _, concl) ← forallMetaTelescope (← inferType c)
      if let some (lhs, rhs) ← parseLe? concl then
        let matchHead := lhs.isAppOfArity ``wideSum 3 && (lhs.appArg!.isMVar || lhs.appArg!.getAppFn.constName? == pHead)
        if matchHead then
          if ← withTransparency .reducible (isDefEq lhs wsTarget) then
            if ← assignPropMVars ctx mvars then
              let pf ← instantiateMVars (mkAppN c mvars); let bnd ← instantiateMVars rhs
              if !pf.hasMVar && !bnd.hasMVar then return some (some bnd, pf)
      else if concl.isAppOfArity ``SmallP 2 then
        let matchHead := concl.appArg!.isMVar || concl.appArg!.getAppFn.constName? == pHead
        if matchHead then
          if ← withTransparency .reducible (isDefEq concl spTarget) then
            if ← assignPropMVars ctx mvars then
              let spPf ← instantiateMVars (mkAppN c mvars)
              if !spPf.hasMVar then return some (none, ← mkAppM ``wideSum_of_smallP #[h15, spPf])
    catch _ => pure ()
    (s.restore : MetaM _); set ws
  return none

meta def pinWS (nExpr p : Expr) (r : Option Expr × Expr) : MetaM (Option Expr × Expr) :=
  match r with
  | (none, pf') => return (none, ← mkAppM ``pin_ws_zero #[nExpr, p, pf'])
  | (some b, pf') => return (some b, ← mkAppM ``pin_ws_le #[nExpr, p, b, pf'])

meta partial def proveWideSum (ctx : BoundCtx) (h15 : Expr) (p : Expr) :
    StateRefT WalkState TermElabM (Option Expr × Expr) := do
  let p := (← instantiateMVars p).headBeta
  if let some res := (← get).wsCache[p]? then return res
  let res ← do
    if let some r ← tryExtraWideSum? ctx h15 p then pure r
    else if p.isAppOfArity ``List.nil 1 then pure (none, mkApp (mkConst ``wideSum_nil_zero) ctx.nExpr)
    else if p.isAppOfArity ``List.cons 3 then
      let (bh, ph) ← proveWideBits ctx h15 p.appFn!.appArg!; let (bt, pt) ← proveWideSum ctx h15 p.appArg!
      match bh, bt with
      | none, none => pure (none, ← mkAppM ``wideSum_cons_zero_both #[ph, pt])
      | none, some b => pure (some b, ← mkAppM ``wideSum_cons_zero_head #[ph, pt])
      | some b, none => pure (some b, ← mkAppM ``wideSum_cons_zero_tail #[ph, pt])
      | some ba, some bb => pure (some (← mkAppM ``HAdd.hAdd #[ba, bb]), ← mkAppM ``wideSum_cons_le #[ph, pt])
    else if p.isAppOfArity ``HAppend.hAppend 6 || p.isAppOfArity ``List.append 3 then
      let (ba, pa) ← proveWideSum ctx h15 p.appFn!.appArg!; let (bb, pb) ← proveWideSum ctx h15 p.appArg!
      match ba, bb with
      | none, none => pure (none, ← mkAppM ``wideSum_append_zero_both #[pa, pb])
      | none, some x => pure (some x, ← mkAppM ``wideSum_append_zero_left #[pa, pb])
      | some x, none => pure (some x, ← mkAppM ``wideSum_append_zero_right #[pa, pb])
      | some x, some y => pure (some (← mkAppM ``HAdd.hAdd #[x, y]), ← mkAppM ``wideSum_append_le #[pa, pb])
    else if p.isAppOfArity ``iteCode 4 then
      let c := p.appFn!.appFn!.appFn!.appArg!; let e := p.appFn!.appFn!.appArg!; let t := p.appFn!.appArg!
      let (be, pe) ← proveWideSum ctx h15 e; let (bt, pt) ← proveWideSum ctx h15 t
      let (t1, t2) ← iteBoundExprs p.appArg! e t
      let some h1 ← proveLeN ctx t1 | throwError "widesum_auto: cannot prove ite branch bound {t1}"
      let some h2 ← proveLeN ctx t2 | throwError "widesum_auto: cannot prove ite jump bound {t2}"
      match be, bt with
      | none, none => pure (none, ← mkAppM ``wideSum_iteCode_zero_both #[h15, c, pe, pt, h1, h2])
      | none, some x => pure (some x, ← mkAppM ``wideSum_iteCode_zero_left #[h15, c, pe, pt, h1, h2])
      | some x, none => pure (some x, ← mkAppM ``wideSum_iteCode_zero_right #[h15, c, pe, pt, h1, h2])
      | some x, some y => pure (some (← mkAppM ``HAdd.hAdd #[x, y]), ← mkAppM ``wideSum_iteCode_le #[h15, c, pe, pt, h1, h2])
    else if p.isLet then pinWS ctx.nExpr p (← proveWideSum ctx h15 (p.letBody!.instantiate1 p.letValue!))
    else if ← isUnfoldableProg p then
      let some p' ← unfoldDefinition? p | throwError "widesum_auto: cannot unfold {p}"
      pinWS ctx.nExpr p (← proveWideSum ctx h15 p')
    else
      let spTy ← mkAppM ``SmallP #[ctx.nExpr, p]; let wsLhs ← mkAppM ``wideSum #[ctx.nExpr, p]
      let mut found : Option (Option Expr × Expr) := none
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        if ← isDefEq decl.type spTy then found := some (none, ← mkAppM ``wideSum_of_smallP #[h15, decl.toExpr]); break
        if let some (lhs, rhs) ← parseLe? decl.type then
          if ← isDefEq lhs wsLhs then found := some (some rhs, decl.toExpr); break
      match found with | some r => pure r | none => throwError "widesum_auto: stuck on program {p}"
  modify fun s => { s with wsCache := s.wsCache.insert p res }
  return res

meta def runSmallPAuto (extras : Array Name) : TacticM Unit := withMainContext do
  let g ← getMainGoal; let ty ← whnfR (← instantiateMVars (← g.getType))
  unless ty.isAppOfArity ``SmallP 2 do throwError "smallp_auto: expected `SmallP N p`, got {ty}"
  let ctx ← buildBoundCtx ty.appFn!.appArg! extras
  let some pf := (← (proveSmallP? ctx ty.appArg!).run {}).1 | throwError "smallp_auto: failed to prove {ty}"
  g.assign pf

meta def runWideSumAuto (extras : Array Name) : TacticM Unit := withMainContext do
  let g ← getMainGoal; let ty ← instantiateMVars (← g.getType); let tyW ← whnfR ty
  if tyW.isAppOfArity ``Eq 3 then
    let lhs ← whnfR tyW.appFn!.appArg!
    if lhs.isAppOfArity ``wideSum 3 then
      if (← evalNatLit? tyW.appArg!) == some 0 then
        let ctx ← buildBoundCtx lhs.appFn!.appArg! extras
        let some h15 := ctx.h15 | throwError "widesum_auto: missing `15 ≤ N`"
        let ((bnd?, pf), _) ← (proveWideSum ctx h15 lhs.appArg!).run {}
        match bnd? with
        | none => g.assign pf; return
        | some b => throwError "widesum_auto: expected `wideSum = 0`, got `{b}`"
  let some (lhs, rhs) ← parseLe? ty | throwError "widesum_auto: expected `wideSum N p ≤ K`, got {ty}"
  let lhs ← whnfR lhs
  unless lhs.isAppOfArity ``wideSum 3 do throwError "widesum_auto: expected `wideSum N p ≤ K`, got {ty}"
  let ctx ← buildBoundCtx lhs.appFn!.appArg! extras
  let some h15 := ctx.h15 | throwError "widesum_auto: missing `15 ≤ N`"
  let ((bnd?, pf), _) ← (proveWideSum ctx h15 lhs.appArg!).run {}
  match bnd? with
  | none => g.assign (← mkAppM ``wideSum_le_of_eq_zero #[rhs, pf])
  | some b =>
    if ← isDefEq b rhs then g.assign pf
    else
      let some hle ← proveByOmega? (← mkAppM ``LE.le #[b, rhs])
        | throwError "widesum_auto: bound `{b}` not ≤ `{rhs}`"
      g.assign (← mkAppM ``Nat.le_trans #[pf, hle])

syntax "smallp_auto" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| smallp_auto) => runSmallPAuto #[]
  | `(tactic| smallp_auto [ $xs,* ]) => do
      runSmallPAuto (← xs.getElems.mapM (fun x => realizeGlobalConstNoOverloadWithInfo x))

syntax "widesum_auto" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| widesum_auto) => runWideSumAuto #[]
  | `(tactic| widesum_auto [ $xs,* ]) => do
      runWideSumAuto (← xs.getElems.mapM (fun x => realizeGlobalConstNoOverloadWithInfo x))
end SmallWideTactics

section DetHelpers
export Computational.Proofs.WordRAM.Compile.AutoCompileMiscCore (blk_r blk_cast)

theorem det_straight_both {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
    [BitCodec (Σ q : spec.Domain, spec.Range q)] {w : Nat} {M : RAMMacros} {p : RAMProgram numRegs}
    (code : List (RAMInstr numRegs)) (o : Nat) (hb : BlockAt p o code)
    {P : RAMCfg numRegs → Prop} {Q : RAMCfg numRegs → RAMCfg numRegs → Prop}
    (h : ∀ c, P c → SafeAll w code c ∧ Q c (execs code c)) :
    DetB (spec := spec) w M p o code.length P (execs code) Q code.length :=
  (det_straight (spec := spec) (w := w) (M := M) (p := p) code o hb).mono'
    (fun c hc => (h c hc).1) (fun c _ hc _ => (h c hc).2) le_rfl

macro "det_fits" : tactic => `(tactic| (
  repeat' constructor
  all_goals first | assumption | (apply fits_two_pow_le; assumption; omega) | (apply fits_mono; assumption; omega) | omega))
end DetHelpers

section TableHelpers
theorem finPost_cast_base {S : Sig} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {hb dst k : Nat} {tc : Ty S} {c : S.Base} (h : tc = .base c) (v : tc.denote) (cc cc' : RAMCfg numRegs) :
    FinPost w enc (.base c) hb dst k (h ▸ v) cc cc' → FinPost w enc tc hb dst k v cc cc' := by cases h; exact id

theorem singleTbl_OK {S : Sig} {O : Ops S} {w B : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {tbl : InlineTbl O} {o₀ : O.Op} {op₀ : InlineOp O o₀}
    (hsupp : ∀ o io, tbl o = some io → ∃ h : o = o₀, h ▸ io = op₀) (hok : op₀.OK w enc B) : tbl.OK w enc B := by
  intro o io h; obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hok

theorem singleTbl_bnd {S : Sig} {O : Ops S} {tbl : InlineTbl O} {o₀ : O.Op} {op₀ : InlineOp O o₀}
    {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N : Nat} {W : O.Op → Nat}
    (hsupp : ∀ o io, tbl o = some io → ∃ h : o = o₀, h ▸ io = op₀) (hx : ∀ v, op₀.x v ≤ X o₀ v)
    (hreq : ∀ ra, op₀.req ra ≤ ra + R) (hlen : ∀ la, op₀.len la ≤ la + L)
    (hgenW : ∀ ga la ra La, GenW N ga la ra La → GenW N (op₀.code ga la) (op₀.len la) (op₀.req ra) (W o₀ + La)) :
    TblBnd tbl X R L N W where
  x_le o io h v := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hx v
  req_le o io h ra := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hreq ra
  len_le o io h la := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hlen la
  genW o io h ga la ra La hA := by obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hgenW ga la ra La hA
end TableHelpers

end Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline
