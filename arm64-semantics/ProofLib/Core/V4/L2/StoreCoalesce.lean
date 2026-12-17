/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base

/-!
# ProofLib V4 `L2` Store Coalescing & Dead-Store Elimination (`ProofLib.Core.V4.L2.StoreCoalesce`)

- **Layer / Role**: ISA-agnostic `L2` raising pass (`prooflib-core`, `Role::Proof`, zero `Arm64`
  and zero target-ISA imports).
- **Exports**:
  - `storeCoalescePass`: CT-safe store coalescing and dead-store elimination pass. Strictly the
    identity in `LeakModel.traced` mode (preserving every `LeakEvent.memWrite` verbatim).
    In `LeakModel.erased` mode, hoists intervening pure ops past stores when doing so strictly
    reduces store count, drops consecutive dead overwrites to the same address, and merges
    adjacent equal-width stores (`w8→w16`, `w16→w32`, `w32→w64`, and constant `w64→w128`) into
    one double-width little-endian store.
  - `storeCoalescePass_refines`: whole-function `FnRefines` soundness theorem for both
    `LeakModel.erased` and `LeakModel.traced`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Fixed-Arity Variable Shifting -/

/-- Whether an `Op` pushes a statically known fixed number of values onto the SSA stack. -/
@[expose] def opHasFixedArity : Op → Bool
  | .call _ _ _ | .callInd _ _ _ | .isaRaw _ _ => false
  | _ => true

/-- Number of SSA values pushed by a fixed-arity `Op` (`0` for variable-arity ops). -/
@[expose] def scOpPushCount : Op → Nat
  | .assert _ | .store _ _ _ | .storeAtm _ _ _ _ | .call _ _ _ | .callInd _ _ _ | .isaRaw _ _ => 0
  | .pure _ _ | .undef _ | .load _ _ | .loadAtm _ _ _
  | .rmwAtm _ _ _ _ _ | .casAtm _ _ _ _ _ _ | .storeExcl _ _ _ _ | .syscall _ _ => 1

/-- Total number of SSA values pushed by a list of fixed-arity `Op`s. -/
@[expose] def opsPushCount : List Op → Nat
  | [] => 0
  | op :: rest => scOpPushCount op + opsPushCount rest

/-- Shift De Bruijn `VarId`s at or above local depth `d` by `+k` to skip `k` inserted values. -/
@[expose] def shiftVar (d k : Nat) (v : VarId) : VarId :=
  if v < d then v else v + k

/-- Shift a list of fixed-arity `Op`s across `k` inserted values starting at local depth `d`. -/
@[expose] def shiftOps (d k : Nat) : List Op → List Op
  | [] => []
  | op :: rest => opMapVars (shiftVar d k) op :: shiftOps (d + scOpPushCount op) k rest

/-- Shift a terminator's `VarId`s across `k` inserted values at local depth `d`. -/
@[expose] def shiftTerm (d k : Nat) (t : Term) : Term :=
  termMapVars (shiftVar d k) t

private theorem opHasFixedArity_mapVars (f : VarId → VarId) (op : Op) :
    opHasFixedArity (opMapVars f op) = opHasFixedArity op := by
  cases op <;> rfl

private theorem shiftOps_preserves_fixedArity (d k : Nat) (ops : List Op)
    (h : ops.all opHasFixedArity = true) :
    (shiftOps d k ops).all opHasFixedArity = true := by
  induction ops generalizing d with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [shiftOps, List.all_cons, Bool.and_eq_true, opHasFixedArity_mapVars]
      exact ⟨h.1, ih (d + scOpPushCount op) h.2⟩

private theorem envGet_shiftVar (localVals newVals envLo : List Val) (v : Nat) :
    envGet (localVals ++ newVals ++ envLo) (shiftVar localVals.length newVals.length v) =
      envGet (localVals ++ envLo) v := by
  unfold shiftVar
  by_cases hlt : v < localVals.length
  · simp only [hlt, ↓reduceIte]
    have hlt2 : v < (localVals ++ newVals).length := by
      rw [List.length_append]; exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
    rw [envGet_append_left hlt2, envGet_append_left hlt, envGet_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    have hle : localVals.length ≤ v := Nat.le_of_not_lt hlt
    have hv1 : v + newVals.length = (v - localVals.length) + (localVals ++ newVals).length := by
      rw [List.length_append, ← Nat.add_assoc, Nat.sub_add_cancel hle]
    have hv2 : v = (v - localVals.length) + localVals.length := (Nat.sub_add_cancel hle).symm
    rw [hv1, envGet_append_right]
    have hR : envGet (localVals ++ envLo) v = envGet envLo (v - localVals.length) := by
      conv => lhs; rw [hv2]
      exact envGet_append_right localVals envLo (v - localVals.length)
    exact hR.symm

private theorem wpTerm_shift_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId) (jump : BlockId → List Val → Prop_)
    (post tailPost : List Val → Prop_) (t : Term) (localVals newVals envLo : List Val) :
    wpTerm A lm envCtx blkId jump post tailPost
      (shiftTerm localVals.length newVals.length t) (localVals ++ newVals ++ envLo) =
    wpTerm A lm envCtx blkId jump post tailPost t (localVals ++ envLo) := by
  have hf := envGet_shiftVar localVals newVals envLo
  have hL := fun vs => envGetList_map (vs := vs) hf
  cases t with
  | switch scrut arms defTgt =>
      simp only [shiftTerm, termMapVars, wpTerm, hf, List.getElem?_map]
      cases arms[(envGet (localVals ++ envLo) scrut).asNat]? with
      | some _ => simp only [Option.map_some, hL]
      | none => cases defTgt <;> simp only [Option.map_none, Option.map_some, hL]
  | _ => simp only [shiftTerm, termMapVars, wpTerm, hf, hL]

private theorem wpOp_shift_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (op : Op) (hFixed : opHasFixedArity op = true)
    (localVals newVals envLo : List Val) (kHi kLo : List Val → Prop_)
    (hk0 : scOpPushCount op = 0 → kHi (localVals ++ newVals ++ envLo) = kLo (localVals ++ envLo))
    (hk1 : scOpPushCount op = 1 → ∀ x : Val,
      kHi (x :: (localVals ++ newVals ++ envLo)) = kLo (x :: (localVals ++ envLo))) :
    wpOp A lm envCtx cfg ab onExit
      (opMapVars (shiftVar localVals.length newVals.length) op)
      (localVals ++ newVals ++ envLo) kHi =
    wpOp A lm envCtx cfg ab onExit op (localVals ++ envLo) kLo := by
  have hf := envGet_shiftVar localVals newVals envLo
  have hL := fun vs => envGetList_map (vs := vs) hf
  cases op with
  | pure pop _ =>
      simp only [opMapVars, wpOp, hL]
      cases pop with
      | bin _ _ =>
          simp only
          split
          · rw [hk1 rfl]
          · exact hk1 rfl _
      | _ => exact hk1 rfl _
  | undef _ => simp only [opMapVars, wpOp]; congr 1; funext v; rw [hk1 rfl v]
  | assert _ | store _ _ _ | storeAtm _ _ _ _ => simp only [opMapVars, wpOp, hf, hk0 rfl]
  | load _ _ =>
      simp only [opMapVars, wpOp, hf]; congr 1; congr 1
      · congr 1; funext _; congr 1; funext _; rw [hk1 rfl]
      · congr 1; congr 1; funext _; rw [hk1 rfl]
  | loadAtm _ _ _ =>
      simp only [opMapVars, wpOp, hf]; congr 1; congr 1; funext _; congr 1; funext _; rw [hk1 rfl]
  | rmwAtm _ _ _ _ _ =>
      simp only [opMapVars, wpOp, hf]; congr 1; congr 1; congr 1; funext _; rw [hk1 rfl]
  | casAtm _ _ _ _ _ _ =>
      simp only [opMapVars, wpOp, hf]; congr 1; congr 1; funext _; rw [hk1 rfl]
  | storeExcl _ _ _ _ =>
      simp only [opMapVars, wpOp, hf]; congr 1; funext fuel; congr 1; congr 1; congr 1
      · congr 1; congr 1; funext s; cases s <;> simp only [hk1 rfl]
      · congr 1; funext _; congr 1; congr 1; congr 1; funext s; cases s <;> simp only [hk1 rfl]
  | syscall _ _ => simp only [opMapVars, wpOp, hf, hL]; congr 1; congr 1; funext r; exact hk1 rfl r
  | call _ _ _ | callInd _ _ _ | isaRaw _ _ => simp [opHasFixedArity] at hFixed

private theorem wpOps_shift_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (ops : List Op) (term : Term) (hFixed : ops.all opHasFixedArity = true)
    (localVals newVals envLo : List Val) :
    wpOps A lm envCtx cfg ab onExit
      (shiftOps localVals.length newVals.length ops) (localVals ++ newVals ++ envLo)
      (fun env' => wpTerm A lm envCtx blkId jump post tailPost
        (shiftTerm (localVals.length + opsPushCount ops) newVals.length term) env') =
    wpOps A lm envCtx cfg ab onExit ops (localVals ++ envLo)
      (fun env' => wpTerm A lm envCtx blkId jump post tailPost term env') := by
  induction ops generalizing localVals with
  | nil =>
      simp only [shiftOps, opsPushCount, Nat.add_zero, wpOps]
      exact wpTerm_shift_eq A lm envCtx blkId jump post tailPost term localVals newVals envLo
  | cons op rest ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hFixed
      simp only [shiftOps, opsPushCount, wpOps]
      refine wpOp_shift_eq A lm envCtx cfg ab onExit op hFixed.1 localVals newVals envLo _ _ ?_ ?_
      · intro h0; simpa [h0, Nat.add_zero] using ih hFixed.2 localVals
      · intro h1 x; simpa [h1, List.length_cons, Nat.add_assoc] using ih hFixed.2 (x :: localVals)

/-! ## 2. Symbolic Constants & Address Decomposition (`sameAddr`, `adjacentAddr`) -/

/-- Resolve an integer constant of width `w` in `st`. -/
@[expose] def resolveConst? (st : List Fact) (w : W) (v : VarId) : Option (BitVec w.bits) :=
  match Fact.resolvePureOp? st v with
  | some (.const w' c, _) => castBv? w' w c
  | _ => none

/-- Canonical base of a 64-bit address expression reconstructed from `List Fact`. -/
inductive AddrBase where
  | var (v : VarId) | alloca (slot : AllocaId) | sym (sym : SymId) | zero
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for AddrBase
end

instance : BEq AddrBase where
  beq a b :=
    match a, b with
    | .var v1, .var v2 => v1 == v2
    | .alloca s1, .alloca s2 => s1 == s2
    | .sym s1, .sym s2 => s1 == s2
    | .zero, .zero => true
    | _, _ => false

private theorem addrBase_beq_eq_true_iff (a b : AddrBase) : (a == b) = true ↔ a = b := by
  cases a <;> cases b <;> simp [BEq.beq]

/-- Recursively decompose `v` in `st` into `(base, offset64)` by following aliases,
    `allocaAddr`, `symAddr`, `const .w64`, and `add`/`sub` with 64-bit constants. -/
@[expose] def resolveAddrOffsetAux (st : List Fact) : Nat → VarId → AddrBase × BitVec 64
  | 0, v => (.var (Fact.resolveAlias st v), 0#64)
  | fuel + 1, v =>
      let v' := Fact.resolveAlias st v
      match Fact.resolvePureOp? st v' with
      | some (.allocaAddr slot off, _) => (.alloca slot, BitVec.ofInt 64 off)
      | some (.symAddr sym off, _) => (.sym sym, BitVec.ofInt 64 off)
      | some (.const .w64 k, _) => (.zero, k)
      | some (.bin .add .w64, [x, y]) =>
          match resolveConst? st .w64 y with
          | some k => let (base, off) := resolveAddrOffsetAux st fuel x; (base, off + k)
          | none =>
              match resolveConst? st .w64 x with
              | some k => let (base, off) := resolveAddrOffsetAux st fuel y; (base, off + k)
              | none => (.var v', 0#64)
      | some (.bin .sub .w64, [x, y]) =>
          match resolveConst? st .w64 y with
          | some k => let (base, off) := resolveAddrOffsetAux st fuel x; (base, off - k)
          | none => (.var v', 0#64)
      | _ => (.var v', 0#64)

/-- Decompose address variable `v` in `st` into `(base, offset64)`. -/
@[expose] def resolveAddrOffset (st : List Fact) (v : VarId) : AddrBase × BitVec 64 :=
  resolveAddrOffsetAux st st.length v

/-- Check whether `a1` and `a2` provably evaluate to the same 64-bit address in `st`. -/
@[expose] def sameAddr (st : List Fact) (a1 a2 : VarId) : Bool :=
  let (b1, o1) := resolveAddrOffset st a1; let (b2, o2) := resolveAddrOffset st a2
  b1 == b2 && o1 == o2

/-- Check whether `a2` provably evaluates to `a1 + delta` in `st`. -/
@[expose] def adjacentAddr (st : List Fact) (a1 a2 : VarId) (delta : Nat) : Bool :=
  let (b1, o1) := resolveAddrOffset st a1; let (b2, o2) := resolveAddrOffset st a2
  b1 == b2 && o2 == o1 + BitVec.ofNat 64 delta

private def evalAddrBase (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (env : List Val) : AddrBase → BitVec 64
  | .var v => (envGet env v).as64
  | .alloca slot => ab slot
  | .sym s => symAddr s
  | .zero => 0#64

private theorem asInt_w64_eq_as64 (v : Val) : v.asInt .w64 = v.as64 := by
  cases v with | int w _ => cases w <;> rfl | _ => rfl

private theorem resolveConst_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w : W} {v : VarId} {k : BitVec w.bits}
    (h : resolveConst? st w v = some k) : envGet env v = .int w k := by
  unfold resolveConst? at h
  cases hPop : Fact.resolvePureOp? st v with
  | none => simp [hPop] at h
  | some p =>
      rw [hPop] at h; rcases p with ⟨pop, args⟩
      cases pop with
      | const w' c =>
          obtain ⟨rfl, rfl⟩ := castBv?_eq_some h
          simpa [evalCorePureOp] using hv.resolvePureOp_eq hPop
      | _ => simp at h

private theorem resolveAddrOffsetAux_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (fuel : Nat) (v : VarId) :
    (envGet env v).as64 =
      evalAddrBase symAddr ab env (resolveAddrOffsetAux st fuel v).1 +
        (resolveAddrOffsetAux st fuel v).2 := by
  induction fuel generalizing v with
  | zero => simp only [resolveAddrOffsetAux, evalAddrBase, BitVec.add_zero]; rw [hv.resolveAlias_eq v]
  | succ fuel ih =>
      simp only [resolveAddrOffsetAux]; rw [← hv.resolveAlias_eq v]
      cases hPop : Fact.resolvePureOp? st (Fact.resolveAlias st v) with
      | none => simp [evalAddrBase]
      | some p =>
          rcases p with ⟨pop, args⟩; have hVal := hv.resolvePureOp_eq hPop
          cases pop with
          | allocaAddr _ _ | symAddr _ _ => dsimp only; rw [hVal]; rfl
          | const w _ =>
              cases w with
              | w64 => dsimp only; rw [hVal]; simp [evalCorePureOp, evalAddrBase]
              | _ => dsimp only; simp [evalAddrBase]
          | bin bop w =>
              cases bop <;> cases w <;> try (dsimp only; simp [evalAddrBase]; done)
              · rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try (dsimp only; simp [evalAddrBase]; done)
                dsimp only
                have hAdd : (envGet env (Fact.resolveAlias st v)).as64 =
                    (envGet env x).as64 + (envGet env y).as64 := by
                  rw [hVal]; simp [evalCorePureOp, evalBinOp, envGetList, argAt, asInt_w64_eq_as64]
                cases hKy : resolveConst? st .w64 y with
                | some k =>
                    dsimp only; have hY : (envGet env y).as64 = k := by rw [resolveConst_sound hv hKy]
                    simp only [hAdd, hY, ih x, BitVec.add_assoc]
                | none =>
                    dsimp only
                    cases hKx : resolveConst? st .w64 x with
                    | some k =>
                        dsimp only; have hX : (envGet env x).as64 = k := by rw [resolveConst_sound hv hKx]
                        simp only [hAdd, hX, ih y]; rw [BitVec.add_comm k, BitVec.add_assoc]
                    | none => simp [evalAddrBase]
              · rcases args with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> try (dsimp only; simp [evalAddrBase]; done)
                dsimp only
                have hSub : (envGet env (Fact.resolveAlias st v)).as64 =
                    (envGet env x).as64 - (envGet env y).as64 := by
                  rw [hVal]; simp [evalCorePureOp, evalBinOp, envGetList, argAt, asInt_w64_eq_as64]
                cases hKy : resolveConst? st .w64 y with
                | some k =>
                    dsimp only; have hY : (envGet env y).as64 = k := by rw [resolveConst_sound hv hKy]
                    rw [hSub, hY, ih x, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
                | none => simp [evalAddrBase]
          | _ => dsimp only; simp [evalAddrBase]

private theorem sameAddr_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {a1 a2 : VarId} (h : sameAddr st a1 a2 = true) :
    (envGet env a1).as64 = (envGet env a2).as64 := by
  unfold sameAddr resolveAddrOffset at h
  simp only [Bool.and_eq_true, addrBase_beq_eq_true_iff, beq_iff_eq] at h
  rw [resolveAddrOffsetAux_sound hv st.length a1, resolveAddrOffsetAux_sound hv st.length a2, h.1, h.2]

private theorem adjacentAddr_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {a1 a2 : VarId} {delta : Nat}
    (h : adjacentAddr st a1 a2 delta = true) :
    (envGet env a2).as64 = (envGet env a1).as64 + BitVec.ofNat 64 delta := by
  unfold adjacentAddr resolveAddrOffset at h
  simp only [Bool.and_eq_true, addrBase_beq_eq_true_iff, beq_iff_eq] at h
  rw [resolveAddrOffsetAux_sound hv st.length a1, resolveAddrOffsetAux_sound hv st.length a2,
    ← h.1, h.2, BitVec.add_assoc]

/-! ## 3. Pure-Op Hoisting Past Stores (`.erased` Mode) -/

/-- Sink pending `Op.store` operations past subsequent `Op.pure` operations so adjacent
    stores separated only by pure address/value computations become contiguous. -/
@[expose] def hoistPurePastStoresAux : List Op → List (MemW × VarId × VarId) → List Op
  | [], pending => pending.map fun (w, a, v) => .store w a v
  | .store w a v :: rest, pending => hoistPurePastStoresAux rest (pending ++ [(w, a, v)])
  | .pure pop args :: rest, pending =>
      .pure pop args :: hoistPurePastStoresAux rest (pending.map fun (w, a, v) => (w, a + 1, v + 1))
  | op :: rest, pending =>
      (pending.map fun (w, a, v) => .store w a v) ++ op :: hoistPurePastStoresAux rest []

private theorem wpOps_append {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → Prop_) :
    wpOps A lm envCtx cfg ab onExit (ops1 ++ ops2) env k =
      wpOps A lm envCtx cfg ab onExit ops1 env fun env' =>
        wpOps A lm envCtx cfg ab onExit ops2 env' k := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, wpOps]; congr 1; funext env'; exact ih env'

private theorem wpOps_pure_stores_comm {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (pending : List (MemW × VarId × VarId))
    (env : List Val) (k : List Val → Prop_) :
    wpOp A .erased envCtx cfg ab onExit (.pure pop args) env (fun env1 =>
      wpOps A .erased envCtx cfg ab onExit
        (pending.map fun (w, a, v) => .store w (a + 1) (v + 1)) env1 k) =
    wpOps A .erased envCtx cfg ab onExit (pending.map fun (w, a, v) => .store w a v) env
      (fun env1 => wpOp A .erased envCtx cfg ab onExit (.pure pop args) env1 k) := by
  simp only [wpOp_pure_erased_eq]
  induction pending with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨w, a, v⟩
      simp only [List.map_cons, wpOps, wpOp]
      have hShift : ∀ x y, envGet (x :: env) (y + 1) = envGet env y := fun _ _ => rfl
      rw [hShift, hShift, ih]

private theorem wpOps_hoistPurePastStores_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ops : List Op) (pending : List (MemW × VarId × VarId)) (env : List Val) (k : List Val → Prop_) :
    wpOps A .erased envCtx cfg ab onExit (hoistPurePastStoresAux ops pending) env k =
      wpOps A .erased envCtx cfg ab onExit ((pending.map fun (w, a, v) => .store w a v) ++ ops) env k := by
  induction ops generalizing pending env with
  | nil => simp [hoistPurePastStoresAux]
  | cons op rest ih =>
      cases op with
      | store w a v =>
          simp only [hoistPurePastStoresAux, ih, List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append]
      | pure pop args =>
          simp only [hoistPurePastStoresAux, wpOps]
          have hStep :
              (fun env1 => wpOps A .erased envCtx cfg ab onExit
                (hoistPurePastStoresAux rest (pending.map fun (w, a, v) => (w, a + 1, v + 1))) env1 k) =
              (fun env1 => wpOps A .erased envCtx cfg ab onExit
                (pending.map fun (w, a, v) => .store w (a + 1) (v + 1)) env1 fun env2 =>
                  wpOps A .erased envCtx cfg ab onExit rest env2 k) := by
            funext env1; rw [ih, wpOps_append, List.map_map]; rfl
          rw [hStep, wpOps_pure_stores_comm]
          exact (wpOps_append A .erased envCtx cfg ab onExit
            (pending.map fun (w, a, v) => .store w a v) (.pure pop args :: rest) env k).symm
      | _ =>
          simp only [hoistPurePastStoresAux, wpOps_append, wpOps]
          congr 1; funext env1; congr 1; funext env2; simpa using ih [] env2

/-! ## 4. Store Coalescing & Dead-Store Elimination Pass -/

/-- Width-doubling map for adjacent little-endian store coalescing. -/
@[expose] def doubleMemW : MemW → Option MemW
  | .w8 => some .w16 | .w16 => some .w32 | .w32 => some .w64 | .w64 => some .w128 | .w128 => none

/-- Convert a scalar memory width to its corresponding `W` (`none` for `.w128`). -/
@[expose] def memWToIntW? : MemW → Option W
  | .w8 => some .w8 | .w16 => some .w16 | .w32 => some .w32 | .w64 => some .w64 | .w128 => none

/-- Combine two constant store operands of width `w` into one double-width constant `CorePureOp`. -/
@[expose] def resolveConstPairOp? (st : List Fact) (w : MemW) (v1 v2 : VarId) : Option CorePureOp :=
  match w with
  | .w8 => do let c1 ← resolveConst? st .w8 v1; let c2 ← resolveConst? st .w8 v2; some (.const .w16 (c2 ++ c1))
  | .w16 => do let c1 ← resolveConst? st .w16 v1; let c2 ← resolveConst? st .w16 v2; some (.const .w32 (c2 ++ c1))
  | .w32 => do let c1 ← resolveConst? st .w32 v1; let c2 ← resolveConst? st .w32 v2; some (.const .w64 (c2 ++ c1))
  | .w64 => do let c1 ← resolveConst? st .w64 v1; let c2 ← resolveConst? st .w64 v2; some (.const128 (c2 ++ c1))
  | .w128 => none

/-- Attempt to coalesce an adjacent equal-width store pair `(a1, v1), (a2, v2)` into a prefix
    of pure ops + one double-width store, returning `(prefixOps, numPushedValues)`. -/
@[expose] def tryCoalescePair (st : List Fact) (w : MemW) (a1 v1 a2 v2 : VarId) :
    Option (List Op × Nat) :=
  match doubleMemW w with
  | none => none
  | some wBig =>
      if adjacentAddr st a1 a2 w.bytes then
        match resolveConstPairOp? st w v1 v2 with
        | some pop => some ([.pure pop [], .store wBig (a1 + 1) 0], 1)
        | none =>
            match memWToIntW? w, memWToIntW? wBig with
            | some wInt, some wBigInt =>
                some ([ .pure (.zext wInt wBigInt) [v1]
                      , .pure (.zext wInt wBigInt) [v2 + 1]
                      , .pure (.insertBits wBigInt wInt.bits wInt.bits) [1, 0]
                      , .store wBig (a1 + 3) 0 ], 3)
            | _, _ => none
      else none

/-- Rewrite decision for an adjacent pair of `Op.store` operations. -/
inductive StorePairAction where
  | dropFirst | coalesce (prefixOps : List Op) (shiftK : Nat)
  deriving Repr

@[expose] section
deriving instance DecidableEq for StorePairAction
end

/-- Decide whether an adjacent store pair drops a dead overwrite or coalesces into one store. -/
@[expose] def classifyStorePair (st : List Fact) (w : MemW) (a1 v1 : VarId)
    (w' : MemW) (a2 v2 : VarId) (restFixed : Bool) : Option StorePairAction :=
  if w == w' then
    if sameAddr st a1 a2 then some .dropFirst
    else if restFixed then (tryCoalescePair st w a1 v1 a2 v2).map fun (ops, k) => .coalesce ops k
    else none
  else none

/-- Fuel-bounded structurally recursive intra-block dead-store elimination and store coalescing
    (reduces in the Lean kernel without well-founded recursion overhead). -/
@[expose] def storeCoalesceOpsAux : Nat → List Fact → List Op → Term → List Op × Term
  | 0, _, ops, term => (ops, term)
  | _ + 1, _, [], term => ([], term)
  | _ + 1, _, [op], term => ([op], term)
  | fuel + 1, st, op1 :: op2 :: rest2, term =>
      match op1, op2 with
      | .store w a1 v1, .store w' a2 v2 =>
          match classifyStorePair st w a1 v1 w' a2 v2 (rest2.all opHasFixedArity) with
          | some .dropFirst => storeCoalesceOpsAux fuel st (.store w' a2 v2 :: rest2) term
          | some (.coalesce prefixOps k) =>
              let (rest', term') := storeCoalesceOpsAux fuel st rest2 term
              (prefixOps ++ shiftOps 0 k rest', shiftTerm (opsPushCount rest') k term')
          | none =>
              let (tail', term') := storeCoalesceOpsAux fuel st (.store w' a2 v2 :: rest2) term
              (.store w a1 v1 :: tail', term')
      | _, _ =>
          let (rest', term') := storeCoalesceOpsAux fuel (Fact.stepOp st op1) (op2 :: rest2) term
          (op1 :: rest', term')

/-- Single-pass intra-block dead-store elimination and adjacent store coalescing. -/
@[expose] def storeCoalesceOps (st : List Fact) (ops : List Op) (term : Term) : List Op × Term :=
  storeCoalesceOpsAux ops.length st ops term

/-- Count `Op.store` operations in a block. -/
@[expose] def countStores (ops : List Op) : Nat :=
  ops.foldl (fun acc op => match op with | .store _ _ _ => acc + 1 | _ => acc) 0

/-- Run one hoist-and-coalesce step on a single block, committing only if store count decreases. -/
@[expose] def storeCoalesceBlockStep (blk : V4Block) : V4Block :=
  let (ops', term') := storeCoalesceOps [] (hoistPurePastStoresAux blk.ops []) blk.term
  if countStores ops' < countStores blk.ops then { blk with ops := ops', term := term' } else blk

/-- Run one hoist-and-coalesce step across all blocks of a function. -/
@[expose] def storeCoalesceFnStep (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.map storeCoalesceBlockStep }

/-- Iterate a function transformation `n` times. -/
@[expose] def iterateFn (step : V4Fn → V4Fn) : Nat → V4Fn → V4Fn
  | 0, fn => fn
  | n + 1, fn => iterateFn step n (step fn)

/-- CT-safe store coalescing and dead-store elimination pass.
    - In `LeakModel.traced` mode: strict identity (preserves every `LeakEvent.memWrite`).
    - In `LeakModel.erased` mode: iterates hoist + dead-store drop + width-doubling coalescing
      up to 4 times (supporting chains up to `16 × w8 → w128`). -/
@[expose] def storeCoalescePass (lm : LeakModel) (fn : V4Fn) : V4Fn :=
  match lm with
  | .traced => fn
  | .erased => iterateFn storeCoalesceFnStep 4 fn

/-! ## 5. Soundness Proofs -/

private theorem list_strong_ind {α : Type} {P : List α → Prop}
    (h : ∀ xs, (∀ ys, ys.length < xs.length → P ys) → P xs) (xs : List α) : P xs := by
  suffices ∀ n xs, xs.length ≤ n → P xs from this xs.length xs (Nat.le_refl _)
  intro n; induction n with
  | zero => intro xs hle; exact h xs fun ys hlt => absurd hlt (by omega)
  | succ n ih => intro xs hle; exact h xs fun ys hlt => ih ys (by omega)

private theorem wpStore_dead_overwrite {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (a : BitVec 64) (w : MemW) (bs1 bs2 : List (BitVec 8)) (kHi kLo : Prop_)
    (hlen1 : bs1.length = w.bytes) (hk : L.Entails kHi kLo) :
    L.Entails
      (L.bupd (L.sepConj (wpWritable L a w.bytes) (L.sepImp (L.ptsTo a .full bs2) kHi)))
      (L.bupd (L.sepConj (wpWritable L a w.bytes)
        (L.sepImp (L.ptsTo a .full bs1)
          (L.bupd (L.sepConj (wpWritable L a w.bytes) (L.sepImp (L.ptsTo a .full bs2) kLo)))))) := by
  letI : IpmLogic Prop_ := L
  refine L.bupd_mono (IpmLogic.sepConj_mono_right (wpWritable L a w.bytes) (L.sepImp_intro ?_))
  refine L.entails_trans ?_ (L.bupd_intro _)
  rw [L.sepConj_comm]
  refine L.sepConj_mono ?_ (IpmLogic.sepImp_mono (L.entails_refl _) hk)
  unfold wpWritable
  refine L.entails_trans ?_ (L.sepOr_intro_right _ _)
  refine L.entails_trans ?_ (L.sepExistsT_intro _ bs1)
  exact L.pure_sepConj_intro_left hlen1 (L.entails_refl _)

private theorem wpStore_coalesce_adj {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (a1 a2 : BitVec 64) (w wBig : MemW) (bs1 bs2 bsBig : List (BitVec 8)) (kHi kLo : Prop_)
    (hA2 : a2 = a1 + BitVec.ofNat 64 w.bytes) (hWBig : wBig.bytes = w.bytes + w.bytes)
    (hBound : w.bytes + w.bytes ≤ 2 ^ 64) (hLen1 : bs1.length = w.bytes)
    (hLen2 : bs2.length = w.bytes) (hBs : bsBig = bs1 ++ bs2) (hk : L.Entails kHi kLo) :
    L.Entails
      (L.bupd (L.sepConj (wpWritable L a1 wBig.bytes) (L.sepImp (L.ptsTo a1 .full bsBig) kHi)))
      (L.bupd (L.sepConj (wpWritable L a1 w.bytes)
        (L.sepImp (L.ptsTo a1 .full bs1)
          (L.bupd (L.sepConj (wpWritable L a2 w.bytes) (L.sepImp (L.ptsTo a2 .full bs2) kLo)))))) := by
  letI : IpmLogic Prop_ := L
  subst hA2; rw [hWBig, hBs]
  have hPt : L.ptsTo a1 .full (bs1 ++ bs2) =
      L.sepConj (L.ptsTo a1 .full bs1) (L.ptsTo (a1 + BitVec.ofNat 64 w.bytes) .full bs2) := by
    have h := L.ptsTo_append (addr := a1) (dq := .full) (bs1 := bs1) (bs2 := bs2) (by omega)
    rw [hLen1] at h; exact h
  rw [hPt]
  refine L.bupd_mono ?_
  refine L.entails_trans
    (IpmLogic.sepConj_mono_left _ (wpWritable_split L a1 w.bytes w.bytes hBound)) ?_
  rw [L.sepConj_assoc]
  refine IpmLogic.sepConj_mono_right (wpWritable L a1 w.bytes) (L.sepImp_intro ?_)
  refine L.entails_trans ?_ (L.bupd_intro _)
  rw [L.sepConj_assoc]
  refine IpmLogic.sepConj_mono_right (wpWritable L (a1 + BitVec.ofNat 64 w.bytes) w.bytes)
    (L.sepImp_intro ?_)
  rw [L.sepConj_assoc]
  exact L.entails_trans (IpmLogic.sepImp_mp _ _) hk

private theorem resolveConstPairOp_sound {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {w wBig : MemW} {v1 v2 : VarId} {pop : CorePureOp}
    (hDouble : doubleMemW w = some wBig) (hConst : resolveConstPairOp? st w v1 v2 = some pop) :
    Val.encodeLE wBig (evalCorePureOp symAddr ab tls pop []) =
      Val.encodeLE w (envGet env v1) ++ Val.encodeLE w (envGet env v2) := by
  cases w <;> simp only [doubleMemW, Option.some.injEq] at hDouble
  · subst hDouble; simp only [resolveConstPairOp?, bind, Option.bind_eq_some_iff, Option.some.injEq] at hConst
    rcases hConst with ⟨c1, hc1, c2, hc2, rfl⟩
    rw [resolveConst_sound hv hc1, resolveConst_sound hv hc2]; exact encodeLE_w16_append c1 c2
  · subst hDouble; simp only [resolveConstPairOp?, bind, Option.bind_eq_some_iff, Option.some.injEq] at hConst
    rcases hConst with ⟨c1, hc1, c2, hc2, rfl⟩
    rw [resolveConst_sound hv hc1, resolveConst_sound hv hc2]; exact encodeLE_w32_append c1 c2
  · subst hDouble; simp only [resolveConstPairOp?, bind, Option.bind_eq_some_iff, Option.some.injEq] at hConst
    rcases hConst with ⟨c1, hc1, c2, hc2, rfl⟩
    rw [resolveConst_sound hv hc1, resolveConst_sound hv hc2]; exact encodeLE_w64_append c1 c2
  · subst hDouble; simp only [resolveConstPairOp?, bind, Option.bind_eq_some_iff, Option.some.injEq] at hConst
    rcases hConst with ⟨c1, hc1, c2, hc2, rfl⟩
    rw [resolveConst_sound hv hc1, resolveConst_sound hv hc2]; exact encodeLE_w128_append c1 c2
  · cases hDouble

private theorem encodeLE_symbolic_pair (w wBig : MemW) (wInt wBigInt : W) (v1 v2 : Val)
    (hDouble : doubleMemW w = some wBig) (hWInt : memWToIntW? w = some wInt)
    (hWBigInt : memWToIntW? wBig = some wBigInt) :
    Val.encodeLE wBig (.int wBigInt (bvInsertBits wInt.bits wInt.bits
      ((v1.asInt wInt).zeroExtend wBigInt.bits) ((v2.asInt wInt).zeroExtend wBigInt.bits))) =
      Val.encodeLE w v1 ++ Val.encodeLE w v2 := by
  cases w <;> simp only [doubleMemW, memWToIntW?, Option.some.injEq] at hDouble hWInt
  · subst hDouble hWInt; simp only [memWToIntW?, Option.some.injEq] at hWBigInt; subst hWBigInt
    have h := bvInsertBits_pair_append (v1.asInt .w8) (v2.asInt .w8)
    change Val.encodeLE .w16 (.int .w16 (bvInsertBits 8 8 ((v1.asInt .w8).zeroExtend (8 + 8))
      ((v2.asInt .w8).zeroExtend (8 + 8)))) = _
    rw [h, encodeLE_w16_append]; simp [Val.encodeLE, Val.asInt_int]
  · subst hDouble hWInt; simp only [memWToIntW?, Option.some.injEq] at hWBigInt; subst hWBigInt
    have h := bvInsertBits_pair_append (v1.asInt .w16) (v2.asInt .w16)
    change Val.encodeLE .w32 (.int .w32 (bvInsertBits 16 16 ((v1.asInt .w16).zeroExtend (16 + 16))
      ((v2.asInt .w16).zeroExtend (16 + 16)))) = _
    rw [h, encodeLE_w32_append]; simp [Val.encodeLE, Val.asInt_int]
  · subst hDouble hWInt; simp only [memWToIntW?, Option.some.injEq] at hWBigInt; subst hWBigInt
    have h := bvInsertBits_pair_append (v1.asInt .w32) (v2.asInt .w32)
    change Val.encodeLE .w64 (.int .w64 (bvInsertBits 32 32 ((v1.asInt .w32).zeroExtend (32 + 32))
      ((v2.asInt .w32).zeroExtend (32 + 32)))) = _
    rw [h, encodeLE_w64_append]; simp [Val.encodeLE, Val.asInt_int]
  · subst hDouble; simp [memWToIntW?] at hWBigInt
  · cases hDouble

private theorem tryCoalescePair_refines {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (st : List Fact) (env : List Val) (w : MemW) (a1 v1 a2 v2 : VarId)
    (prefixOps : List Op) (k : Nat)
    (hValid : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env)
    (hPair : tryCoalescePair st w a1 v1 a2 v2 = some (prefixOps, k))
    (kHi kLo : List Val → Prop_)
    (hk : ∀ newVals : List Val, newVals.length = k → A.logic.Entails (kHi (newVals ++ env)) (kLo env)) :
    A.logic.Entails
      (wpOps A .erased envCtx cfg ab onExit prefixOps env kHi)
      (wpOp A .erased envCtx cfg ab onExit (.store w a1 v1) env fun env1 =>
        wpOp A .erased envCtx cfg ab onExit (.store w a2 v2) env1 kLo) := by
  unfold tryCoalescePair at hPair
  cases hDouble : doubleMemW w with
  | none => simp [hDouble] at hPair
  | some wBig =>
      rw [hDouble] at hPair
      have hWBigBytes : wBig.bytes = w.bytes + w.bytes := by
        cases w <;> simp [doubleMemW] at hDouble <;> subst hDouble <;> rfl
      have hBound : w.bytes + w.bytes ≤ 2 ^ 64 := by cases w <;> decide
      by_cases hAdj : adjacentAddr st a1 a2 w.bytes = true
      · simp only [hAdj, ↓reduceIte] at hPair
        have hA2 := adjacentAddr_sound hValid hAdj
        cases hConst : resolveConstPairOp? st w v1 v2 with
        | some pop =>
            simp only [hConst, Option.some.injEq, Prod.mk.injEq] at hPair; rcases hPair with ⟨rfl, rfl⟩
            have hEnc := resolveConstPairOp_sound hValid hDouble hConst
            simp only [wpOps, wpOp_pure_erased_eq, envGetList]
            simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]
            exact wpStore_coalesce_adj A.logic (envGet env a1).as64 (envGet env a2).as64 w wBig
              (Val.encodeLE w (envGet env v1)) (Val.encodeLE w (envGet env v2))
              (Val.encodeLE wBig (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop []))
              _ _ hA2 hWBigBytes hBound (Val.encodeLE_length w _) (Val.encodeLE_length w _) hEnc
              (hk [evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop []] rfl)
        | none =>
            rw [hConst] at hPair
            cases hWInt : memWToIntW? w with
            | none => simp [hWInt] at hPair
            | some wInt =>
                cases hWBigInt : memWToIntW? wBig with
                | none => simp [hWInt, hWBigInt] at hPair
                | some wBigInt =>
                    simp only [hWInt, hWBigInt, Option.some.injEq, Prod.mk.injEq] at hPair
                    rcases hPair with ⟨rfl, rfl⟩
                    let valLo := Val.int wBigInt (((envGet env v1).asInt wInt).zeroExtend wBigInt.bits)
                    let valHi := Val.int wBigInt (((envGet env v2).asInt wInt).zeroExtend wBigInt.bits)
                    let valBig := Val.int wBigInt (bvInsertBits wInt.bits wInt.bits
                      (((envGet env v1).asInt wInt).zeroExtend wBigInt.bits)
                      (((envGet env v2).asInt wInt).zeroExtend wBigInt.bits))
                    have hEnc := encodeLE_symbolic_pair w wBig wInt wBigInt
                      (envGet env v1) (envGet env v2) hDouble hWInt hWBigInt
                    simp only [wpOps, wpOp_pure_erased_eq]
                    have hEval1 : evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg)
                        (.zext wInt wBigInt) (envGetList env [v1]) = valLo := rfl
                    have hEval2 : evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg)
                        (.zext wInt wBigInt) (envGetList (valLo :: env) [v2 + 1]) = valHi := rfl
                    have hEval3 : evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg)
                        (.insertBits wBigInt wInt.bits wInt.bits)
                        (envGetList (valHi :: valLo :: env) [1, 0]) = valBig := by
                      simp [evalCorePureOp, envGetList, argAt, envGet, valLo, valHi, valBig,
                        Val.asInt_int]
                    rw [hEval1, hEval2, hEval3]
                    simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]
                    exact wpStore_coalesce_adj A.logic (envGet env a1).as64 (envGet env a2).as64
                      w wBig (Val.encodeLE w (envGet env v1)) (Val.encodeLE w (envGet env v2))
                      (Val.encodeLE wBig valBig) _ _ hA2 hWBigBytes hBound
                      (Val.encodeLE_length w _) (Val.encodeLE_length w _) hEnc
                      (hk [valBig, valHi, valLo] rfl)
      · simp [hAdj] at hPair

private theorem tryCoalescePair_fixedArity {st : List Fact} {w : MemW} {a1 v1 a2 v2 : VarId}
    {prefixOps : List Op} {k : Nat} (h : tryCoalescePair st w a1 v1 a2 v2 = some (prefixOps, k)) :
    prefixOps.all opHasFixedArity = true := by
  unfold tryCoalescePair at h
  cases hD : doubleMemW w with
  | none => simp [hD] at h
  | some wBig =>
      rw [hD] at h
      by_cases hAdj : adjacentAddr st a1 a2 w.bytes = true
      · simp only [hAdj, ↓reduceIte] at h
        cases hC : resolveConstPairOp? st w v1 v2 with
        | some _ => simp only [hC, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; rfl
        | none =>
            rw [hC] at h
            cases hW1 : memWToIntW? w with
            | none => simp [hW1] at h
            | some _ =>
                cases hW2 : memWToIntW? wBig with
                | none => simp [hW1, hW2] at h
                | some _ =>
                    simp only [hW1, hW2, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, _⟩; rfl
      · simp [hAdj] at h

private theorem classifyStorePair_dropFirst {st w a1 v1 w' a2 v2 rf}
    (h : classifyStorePair st w a1 v1 w' a2 v2 rf = some .dropFirst) :
    w = w' ∧ sameAddr st a1 a2 = true := by
  unfold classifyStorePair at h
  by_cases hW : (w == w') = true
  · have hWEq : w = w' := by cases w <;> cases w' <;> simp_all [BEq.beq]
    simp only [hW, ↓reduceIte] at h
    by_cases hS : sameAddr st a1 a2 = true
    · exact ⟨hWEq, hS⟩
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at h; split at h <;> simp at h
  · simp [hW] at h

private theorem classifyStorePair_coalesce {st w a1 v1 w' a2 v2 rf prefixOps k}
    (h : classifyStorePair st w a1 v1 w' a2 v2 rf = some (.coalesce prefixOps k)) :
    w = w' ∧ rf = true ∧ tryCoalescePair st w a1 v1 a2 v2 = some (prefixOps, k) := by
  unfold classifyStorePair at h
  by_cases hW : (w == w') = true
  · have hWEq : w = w' := by cases w <;> cases w' <;> simp_all [BEq.beq]
    simp only [hW, ↓reduceIte] at h
    by_cases hS : sameAddr st a1 a2 = true
    · simp [hS] at h
    · simp only [hS, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hRf : rf = true
      · simp only [hRf, ↓reduceIte, Option.map_eq_some_iff] at h
        rcases h with ⟨⟨_, _⟩, hP, hEq⟩; cases hEq; exact ⟨hWEq, hRf, hP⟩
      · simp [hRf] at h
  · simp [hW] at h

private theorem storeCoalesceOpsAux_preserves_fixedArity (fuel : Nat) (st : List Fact)
    (ops : List Op) (term : Term) (hFixed : ops.all opHasFixedArity = true) :
    (storeCoalesceOpsAux fuel st ops term).1.all opHasFixedArity = true := by
  induction fuel generalizing st ops term with
  | zero => simpa [storeCoalesceOpsAux] using hFixed
  | succ fuel ih =>
      cases ops with
      | nil => simp [storeCoalesceOpsAux]
      | cons op1 rest =>
          cases rest with
          | nil => simpa [storeCoalesceOpsAux] using hFixed
          | cons op2 rest2 =>
              simp only [List.all_cons, Bool.and_eq_true] at hFixed
              simp only [storeCoalesceOpsAux]
              cases op1 with
              | store w a1 v1 =>
                  cases op2 with
                  | store w' a2 v2 =>
                      dsimp only
                      cases hAct : classifyStorePair st w a1 v1 w' a2 v2 (rest2.all opHasFixedArity) with
                      | some act =>
                          cases act with
                          | dropFirst =>
                              exact ih st (.store w' a2 v2 :: rest2) term (by simp [hFixed.2])
                          | coalesce prefixOps k =>
                              obtain ⟨_, hRf, hPair⟩ := classifyStorePair_coalesce hAct
                              simp only [List.all_append, Bool.and_eq_true]
                              exact ⟨tryCoalescePair_fixedArity hPair,
                                shiftOps_preserves_fixedArity 0 k _ (ih st rest2 term hRf)⟩
                      | none =>
                          simp only [List.all_cons, Bool.and_eq_true]
                          exact ⟨rfl, ih st (.store w' a2 v2 :: rest2) term (by simp [hFixed.2])⟩
                  | _ =>
                      simp only [List.all_cons, Bool.and_eq_true]
                      exact ⟨rfl, ih (Fact.stepOp st (.store w a1 v1)) (_ :: rest2) term
                        (by simp [hFixed.2])⟩
              | _ =>
                  simp only [List.all_cons, Bool.and_eq_true]
                  exact ⟨hFixed.1, ih (Fact.stepOp st _) (op2 :: rest2) term (by simp [hFixed.2])⟩

private theorem storeCoalesceOpsAux_refines {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (fuel : Nat) (ops : List Op) (st : List Fact) (env : List Val) (term : Term)
    (hValid : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env) :
    A.logic.Entails
      (wpOps A .erased envCtx cfg ab onExit (storeCoalesceOpsAux fuel st ops term).1 env fun env' =>
        wpTerm A .erased envCtx blkId jump post tailPost (storeCoalesceOpsAux fuel st ops term).2 env')
      (wpOps A .erased envCtx cfg ab onExit ops env fun env' =>
        wpTerm A .erased envCtx blkId jump post tailPost term env') := by
  induction fuel generalizing ops st env term with
  | zero => exact A.logic.entails_refl _
  | succ fuel ih =>
      cases ops with
      | nil => exact A.logic.entails_refl _
      | cons op1 rest =>
          cases rest with
          | nil => exact A.logic.entails_refl _
          | cons op2 rest2 =>
              simp only [storeCoalesceOpsAux]
              cases op1 with
              | store w a1 v1 =>
                  cases op2 with
                  | store w' a2 v2 =>
                      dsimp only
                      cases hAct : classifyStorePair st w a1 v1 w' a2 v2 (rest2.all opHasFixedArity) with
                      | some act =>
                          cases act with
                          | dropFirst =>
                              dsimp only; obtain ⟨rfl, hSame⟩ := classifyStorePair_dropFirst hAct
                              have hAddrEq := sameAddr_sound hValid hSame
                              refine A.logic.entails_trans
                                (ih (.store w a2 v2 :: rest2) st env term hValid) ?_
                              simp only [wpOps, wpOp, A.emitLeak_erased, A.logic.emp_sepConj, hAddrEq]
                              exact wpStore_dead_overwrite A.logic (envGet env a2).as64 w
                                (Val.encodeLE w (envGet env v1)) (Val.encodeLE w (envGet env v2))
                                _ _ (Val.encodeLE_length w _) (A.logic.entails_refl _)
                          | coalesce prefixOps k =>
                              dsimp only; obtain ⟨rfl, hFixed, hPair⟩ := classifyStorePair_coalesce hAct
                              simp only [wpOps_append, wpOps]
                              refine tryCoalescePair_refines A envCtx cfg ab onExit st env w
                                a1 v1 a2 v2 prefixOps k hValid hPair _ _ ?_
                              intro newVals hNewLen
                              have hShift := wpOps_shift_eq A .erased envCtx cfg ab onExit blkId
                                jump post tailPost (storeCoalesceOpsAux fuel st rest2 term).1
                                (storeCoalesceOpsAux fuel st rest2 term).2
                                (storeCoalesceOpsAux_preserves_fixedArity fuel st rest2 term hFixed)
                                [] newVals env
                              simp only [List.length_nil, List.nil_append, Nat.zero_add,
                                hNewLen] at hShift
                              rw [hShift]
                              exact ih rest2 st env term hValid
                      | none =>
                          dsimp only; simp only [wpOps]
                          exact wpOp_stepFact_preserve A .erased envCtx cfg ab onExit
                            (.store w a1 v1) st env _ _ hValid fun env' hValid' =>
                              ih (.store w' a2 v2 :: rest2) st env' term hValid'
                  | _ =>
                      dsimp only; simp only [wpOps]
                      exact wpOp_stepFact_preserve A .erased envCtx cfg ab onExit
                        (.store w a1 v1) st env _ _ hValid fun env' hValid' =>
                          ih (_ :: rest2) (Fact.stepOp st (.store w a1 v1)) env' term hValid'
              | _ =>
                  dsimp only; simp only [wpOps]
                  exact wpOp_stepFact_preserve A .erased envCtx cfg ab onExit
                    _ st env _ _ hValid fun env' hValid' =>
                      ih (op2 :: rest2) (Fact.stepOp st _) env' term hValid'

private theorem storeCoalesceOps_refines {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (ops : List Op) (st : List Fact) (env : List Val) (term : Term)
    (hValid : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env) :
    A.logic.Entails
      (wpOps A .erased envCtx cfg ab onExit (storeCoalesceOps st ops term).1 env fun env' =>
        wpTerm A .erased envCtx blkId jump post tailPost (storeCoalesceOps st ops term).2 env')
      (wpOps A .erased envCtx cfg ab onExit ops env fun env' =>
        wpTerm A .erased envCtx blkId jump post tailPost term env') :=
  storeCoalesceOpsAux_refines A envCtx cfg ab onExit blkId jump post tailPost
    ops.length ops st env term hValid

private theorem storeCoalesceFnStep_refines {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefines A .erased ctx hPers (storeCoalesceFnStep fn) fn := by
  refine FnRefines.of_block_equiv A .erased ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [storeCoalesceFnStep, List.getElem?_map, Option.map_eq_none_iff] at hNone; exact hNone
  · intro blkId bHi hHi
    simp only [storeCoalesceFnStep, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩; refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    unfold storeCoalesceBlockStep; dsimp only; split
    · have hCoal := storeCoalesceOps_refines A envCtx cfg ab onExit blkId jump post tailPost
        (hoistPurePastStoresAux bLo.ops []) [] args.reverse bLo.term (FactValid.nil _)
      have hHoist := wpOps_hoistPurePastStores_eq A envCtx cfg ab onExit bLo.ops [] args.reverse
        (fun env' => wpTerm A .erased envCtx blkId jump post tailPost bLo.term env')
      simp only [List.map_nil, List.nil_append] at hHoist
      rw [← hHoist]; exact hCoal
    · exact A.logic.entails_refl _

private theorem iterateFn_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (step : V4Fn → V4Fn)
    (hStep : ∀ fn, FnRefines A lm ctx hPers (step fn) fn) (n : Nat) (fn : V4Fn) :
    FnRefines A lm ctx hPers (iterateFn step n fn) fn := by
  induction n generalizing fn with
  | zero => exact FnRefines.refl A lm ctx hPers fn
  | succ n ih => exact FnRefines.trans (ih (step fn)) (hStep fn)

/-- Whole-function soundness of `storeCoalescePass` in both `.erased` and `.traced` modes. -/
theorem storeCoalescePass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefines A lm ctx hPers (storeCoalescePass lm fn) fn := by
  cases lm with
  | traced => exact FnRefines.refl A .traced ctx hPers fn
  | erased =>
      exact iterateFn_refines A .erased ctx hPers storeCoalesceFnStep
        (storeCoalesceFnStep_refines A ctx hPers) 4 fn

private theorem storeCoalesceFnStep_refines_term {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesTerm A .erased ctx hPers (storeCoalesceFnStep fn) fn := by
  refine FnRefinesTerm.of_block_equiv A .erased ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [storeCoalesceFnStep, List.getElem?_map, Option.map_eq_none_iff] at hNone; exact hNone
  · intro blkId bHi hHi
    simp only [storeCoalesceFnStep, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩; refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    unfold storeCoalesceBlockStep; dsimp only; split
    · have hCoal := storeCoalesceOps_refines A envCtx cfg ab onExit blkId jump post tailPost
        (hoistPurePastStoresAux bLo.ops []) [] args.reverse bLo.term (FactValid.nil _)
      have hHoist := wpOps_hoistPurePastStores_eq A envCtx cfg ab onExit bLo.ops [] args.reverse
        (fun env' => wpTerm A .erased envCtx blkId jump post tailPost bLo.term env')
      simp only [List.map_nil, List.nil_append] at hHoist
      rw [← hHoist]; exact hCoal
    · exact A.logic.entails_refl _

private theorem iterateFn_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (step : V4Fn → V4Fn)
    (hStep : ∀ fn, FnRefinesTerm A lm ctx hPers (step fn) fn) (n : Nat) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (iterateFn step n fn) fn := by
  induction n generalizing fn with
  | zero => exact FnRefinesTerm.refl A lm ctx hPers fn
  | succ n ih => exact FnRefinesTerm.trans (ih (step fn)) (hStep fn)

/-- Whole-function total-correctness soundness (`FnRefinesTerm`) of `storeCoalescePass` in both
    `.erased` and `.traced` modes. -/
theorem storeCoalescePass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (storeCoalescePass lm fn) fn := by
  cases lm with
  | traced => exact FnRefinesTerm.refl A .traced ctx hPers fn
  | erased =>
      exact iterateFn_refines_term A .erased ctx hPers storeCoalesceFnStep
        (storeCoalesceFnStep_refines_term A ctx hPers) 4 fn

private theorem storeCoalesceFnStep_refines_partial {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesPartial A .erased ctx hPers (storeCoalesceFnStep fn) fn := by
  refine FnRefinesPartial.of_block_equiv A .erased ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [storeCoalesceFnStep, List.getElem?_map, Option.map_eq_none_iff] at hNone; exact hNone
  · intro blkId bHi hHi
    simp only [storeCoalesceFnStep, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩; refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    unfold storeCoalesceBlockStep; dsimp only; split
    · have hCoal := storeCoalesceOps_refines A envCtx cfg ab onExit blkId jump post tailPost
        (hoistPurePastStoresAux bLo.ops []) [] args.reverse bLo.term (FactValid.nil _)
      have hHoist := wpOps_hoistPurePastStores_eq A envCtx cfg ab onExit bLo.ops [] args.reverse
        (fun env' => wpTerm A .erased envCtx blkId jump post tailPost bLo.term env')
      simp only [List.map_nil, List.nil_append] at hHoist
      rw [← hHoist]; exact hCoal
    · exact A.logic.entails_refl _

private theorem iterateFn_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (step : V4Fn → V4Fn)
    (hStep : ∀ fn, FnRefinesPartial A lm ctx hPers (step fn) fn) (n : Nat) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (iterateFn step n fn) fn := by
  induction n generalizing fn with
  | zero => exact FnRefinesPartial.refl A lm ctx hPers fn
  | succ n ih => exact FnRefinesPartial.trans (ih (step fn)) (hStep fn)

/-- Whole-function partial-correctness soundness (`FnRefinesPartial`) of `storeCoalescePass` in
    both `.erased` and `.traced` modes. -/
theorem storeCoalescePass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (storeCoalescePass lm fn) fn := by
  cases lm with
  | traced => exact FnRefinesPartial.refl A .traced ctx hPers fn
  | erased =>
      exact iterateFn_refines_partial A .erased ctx hPers storeCoalesceFnStep
        (storeCoalesceFnStep_refines_partial A ctx hPers) 4 fn

/-! ## 6. Linear-Time Kernel Evaluation Lemmas -/

/-- On any store-free block (`countStores blk.ops = 0`), `storeCoalesceBlockStep` is the identity. -/
theorem storeCoalesceBlockStep_of_countStores_zero {blk : V4Block}
    (h : countStores blk.ops = 0) :
    storeCoalesceBlockStep blk = blk := by
  unfold storeCoalesceBlockStep
  simp only [h, Nat.not_lt_zero, ↓reduceIte]

/-- On any store-free block (`countStores blk.ops = 0`), the 4-iteration store-coalescing composite
    is the identity, collapsing 256× kernel re-evaluation to a single store-count check. -/
theorem storeCoalesceBlock_of_countStores_zero {blk : V4Block}
    (h : countStores blk.ops = 0) :
    storeCoalesceBlockStep (storeCoalesceBlockStep
      (storeCoalesceBlockStep (storeCoalesceBlockStep blk))) = blk := by
  have h1 := storeCoalesceBlockStep_of_countStores_zero h
  rw [h1, h1, h1, h1]

/-- Linear-time decomposition of `storeCoalesceBlockStep` binding hoisted ops, coalesced result,
    and store counts as explicit arguments so each sub-computation is evaluated once. -/
theorem storeCoalesceBlockStep_eq {blk : V4Block} {ops1 ops' : List Op} {term' : Term}
    {c0 c' : Nat}
    (hHoist : hoistPurePastStoresAux blk.ops [] = ops1)
    (hCoal : storeCoalesceOps [] ops1 blk.term = (ops', term'))
    (hC0 : countStores blk.ops = c0)
    (hC' : countStores ops' = c') :
    storeCoalesceBlockStep blk =
      if c' < c0 then { blk with ops := ops', term := term' } else blk := by
  unfold storeCoalesceBlockStep
  rw [hHoist, hCoal, hC0]
  dsimp only
  rw [hC']

/-- Linear-time `storeCoalesceBlockStep` equality when store count strictly decreases. -/
theorem storeCoalesceBlockStep_eq_changed {blk : V4Block} {ops1 ops' : List Op} {term' : Term}
    {c0 c' : Nat}
    (hHoist : hoistPurePastStoresAux blk.ops [] = ops1)
    (hCoal : storeCoalesceOps [] ops1 blk.term = (ops', term'))
    (hC0 : countStores blk.ops = c0)
    (hC' : countStores ops' = c')
    (hLt : Nat.blt c' c0 = true) :
    storeCoalesceBlockStep blk = { blk with ops := ops', term := term' } := by
  rw [storeCoalesceBlockStep_eq hHoist hCoal hC0 hC']
  have h : c' < c0 := by
    simp only [Nat.blt, Nat.ble_eq] at hLt
    omega
  simp only [h, ↓reduceIte]

/-- Linear-time `storeCoalesceBlockStep` equality when store count does not decrease. -/
theorem storeCoalesceBlockStep_eq_unchanged {blk : V4Block} {ops1 ops' : List Op} {term' : Term}
    {c0 c' : Nat}
    (hHoist : hoistPurePastStoresAux blk.ops [] = ops1)
    (hCoal : storeCoalesceOps [] ops1 blk.term = (ops', term'))
    (hC0 : countStores blk.ops = c0)
    (hC' : countStores ops' = c')
    (hGe : Nat.blt c' c0 = false) :
    storeCoalesceBlockStep blk = blk := by
  rw [storeCoalesceBlockStep_eq hHoist hCoal hC0 hC']
  have h : ¬ c' < c0 := by
    intro hlt
    have h1 : (c' + 1).ble c0 = true := Nat.ble_eq.mpr hlt
    simp only [Nat.blt] at hGe
    rw [h1] at hGe
    cases hGe
  simp only [h, ↓reduceIte]

/-- Fixed-point shortcut for the 4-iteration store-coalescing composite. -/
theorem storeCoalesceBlock_of_step_eq_self {blk : V4Block}
    (h : storeCoalesceBlockStep blk = blk) :
    storeCoalesceBlockStep (storeCoalesceBlockStep
      (storeCoalesceBlockStep (storeCoalesceBlockStep blk))) = blk := by
  rw [h, h, h, h]

/-- Chain four explicit `storeCoalesceBlockStep` equalities in linear time. -/
theorem storeCoalesceBlock_eq {b0 b1 b2 b3 b4 : V4Block}
    (h1 : storeCoalesceBlockStep b0 = b1)
    (h2 : storeCoalesceBlockStep b1 = b2)
    (h3 : storeCoalesceBlockStep b2 = b3)
    (h4 : storeCoalesceBlockStep b3 = b4) :
    storeCoalesceBlockStep (storeCoalesceBlockStep
      (storeCoalesceBlockStep (storeCoalesceBlockStep b0))) = b4 := by
  rw [h1, h2, h3, h4]

end ProofLib.V4.L2
