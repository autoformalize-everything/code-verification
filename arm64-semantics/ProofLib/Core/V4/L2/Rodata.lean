/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base

/-!
# ProofLib V4 `L2` Rodata Constant Folding (`ProofLib.Core.V4.L2.Rodata`)

- **Layer / Role**: ISA-agnostic `L2` raising pass (`prooflib-core`, `Role::Proof`,
  zero `Arm64` and zero target-ISA imports).
- **Design**:
  - `RodataEntry` / `RodataTable` describe persistent `.discarded` read-only data slices anchored
    at `symAddr envCtx sym + BitVec.ofInt 64 addend`, supporting both exact and sub-slice lookups
    via `RodataTable.lookup`.
  - `RodataCtxOk` and `rodataCtx` connect a `RodataTable` to the persistent separation-logic
    context `ctx` of `FnRefines`.
  - `rodataPass` folds `Op.load w addr` from known rodata addresses (including `symAddr` plus
    constant 64-bit offsets) into `Op.pure (constOpOfBytes w bs) []` in `.erased` mode, while
    remaining a no-op in `.traced` mode (preserving `LeakEvent.memRead`) and on syscall functions
    (unless `rodataPassForce` is invoked with `SyscallPersFrame`).
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Rodata Table & Sub-Slice Lookup -/

/-- A contiguous read-only byte slice anchored at `sym + addend`. -/
structure RodataEntry where
  sym : SymId
  addend : Int
  bytes : List (BitVec 8)
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for RodataEntry
end

instance : BEq RodataEntry where
  beq a b := a.sym == b.sym && a.addend == b.addend && a.bytes == b.bytes

/-- Static table of persistent read-only data entries. -/
abbrev RodataTable := List RodataEntry

/-- Look up `w.bytes` bytes at `(sym, addend)` in `ro`, matching the first entry covering the
    requested range (supporting both exact and sub-slice matches). -/
@[expose] def RodataTable.lookup (ro : RodataTable) (sym : SymId) (addend : Int) (w : MemW) :
    Option (List (BitVec 8)) :=
  match ro with
  | [] => none
  | e :: rest =>
      if e.sym == sym && decide (e.addend ≤ addend) &&
          decide ((addend - e.addend).toNat + w.bytes ≤ e.bytes.length) then
        some ((e.bytes.drop (addend - e.addend).toNat).take w.bytes)
      else
        RodataTable.lookup rest sym addend w

theorem RodataTable.lookup_spec {ro : RodataTable} {sym : SymId} {addend : Int} {w : MemW}
    {bs : List (BitVec 8)} (h : RodataTable.lookup ro sym addend w = some bs) :
    ∃ e : RodataEntry, e ∈ ro ∧ e.sym = sym ∧ e.addend ≤ addend ∧
      (addend - e.addend).toNat + w.bytes ≤ e.bytes.length ∧
      bs = (e.bytes.drop (addend - e.addend).toNat).take w.bytes := by
  induction ro with
  | nil => simp [RodataTable.lookup] at h
  | cons e rest ih =>
      simp only [RodataTable.lookup] at h
      split at h
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
        rcases hCond with ⟨⟨hSym, hLe⟩, hBound⟩
        simp only [Option.some.injEq] at h
        exact ⟨e, List.mem_cons_self, hSym, hLe, hBound, h.symm⟩
      · obtain ⟨e', hMem, hSym, hLe, hBound, hEq⟩ := ih h
        exact ⟨e', List.mem_cons_of_mem e hMem, hSym, hLe, hBound, hEq⟩

theorem RodataTable.lookup_length {ro : RodataTable} {sym : SymId} {addend : Int} {w : MemW}
    {bs : List (BitVec 8)} (h : RodataTable.lookup ro sym addend w = some bs) :
    bs.length = w.bytes := by
  obtain ⟨e, _, _, _, hBound, rfl⟩ := RodataTable.lookup_spec h
  simp only [List.length_take, List.length_drop]
  omega

/-! ## 2. Persistent Rodata Context (`RodataCtxOk`, `rodataCtx`) -/

/-- Persistent context `ctx` entails `.discarded` read-only `ptsTo` for every entry in `ro`. -/
@[expose] def RodataCtxOk {Prop_ : Type} (A : V4Arch Prop_) (ctx : Prop_)
    (ro : RodataTable) : Prop :=
  ∀ (envCtx : A.EnvCtx) (e : RodataEntry), e ∈ ro →
    A.logic.Entails (A.logic.pers ctx)
      (A.logic.ptsTo (A.symAddr envCtx e.sym + BitVec.ofInt 64 e.addend) .discarded e.bytes)

/-- Canonical persistent separation-logic context holding `.discarded` ownership of every entry in
    `ro` across all symbol environments `envCtx`. -/
@[expose] def rodataCtx {Prop_ : Type} (A : V4Arch Prop_) (ro : RodataTable) : Prop_ :=
  A.logic.pers
    (A.logic.sepForallT fun envCtx : A.EnvCtx =>
      ro.foldr
        (fun e acc =>
          A.logic.sepConj
            (A.logic.ptsTo (A.symAddr envCtx e.sym + BitVec.ofInt 64 e.addend) .discarded e.bytes)
            acc)
        A.logic.emp)

theorem rodataCtx_persistent {Prop_ : Type} (A : V4Arch Prop_) (ro : RodataTable) :
    A.logic.Persistent (rodataCtx A ro) :=
  A.logic.persistent_of_pers_eq _ (A.logic.pers_idem _)

theorem rodataCtx_ok {Prop_ : Type} (A : V4Arch Prop_) (ro : RodataTable) :
    RodataCtxOk A (rodataCtx A ro) ro := by
  intro envCtx e hMem
  let L := A.logic
  letI : IpmLogic Prop_ := L
  refine L.entails_trans (L.pers_elim _) ?_
  refine L.entails_trans (L.pers_elim _) ?_
  refine L.entails_trans (L.sepForallT_elim _ envCtx) ?_
  induction ro with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hMem with rfl | hTl
      · exact L.sepConj_elim_left _ _
      · exact L.entails_trans (IpmLogic.sepConj_elim_right _ _) (ih hTl)

theorem rodataCtxOk_nil {Prop_ : Type} (A : V4Arch Prop_) (ctx : Prop_) :
    RodataCtxOk A ctx [] := by
  intro _ _ hMem
  cases hMem

private theorem bitvec_ofInt_add_toNat_sub {a b : Int} (h : a ≤ b) :
    BitVec.ofInt 64 a + BitVec.ofNat 64 (b - a).toNat = BitVec.ofInt 64 b := by
  have hNat : BitVec.ofNat 64 (b - a).toNat = BitVec.ofInt 64 ((b - a).toNat : Int) := by
    rw [BitVec.ofInt_natCast]
  rw [hNat, Int.toNat_of_nonneg (by omega), ← BitVec.ofInt_add]
  congr 1
  omega

/-- Extract `.discarded` `ptsTo` for any sub-slice matched by `RodataTable.lookup`. -/
theorem RodataCtxOk.ptsTo_of_lookup {Prop_ : Type} {A : V4Arch Prop_} {ctx : Prop_}
    {ro : RodataTable} (hRo : RodataCtxOk A ctx ro) (envCtx : A.EnvCtx)
    {sym : SymId} {addend : Int} {w : MemW} {bs : List (BitVec 8)}
    (hLookup : RodataTable.lookup ro sym addend w = some bs) :
    A.logic.Entails (A.logic.pers ctx)
      (A.logic.ptsTo (A.symAddr envCtx sym + BitVec.ofInt 64 addend) .discarded bs) := by
  obtain ⟨e, hMem, rfl, hLe, hBound, rfl⟩ := RodataTable.lookup_spec hLookup
  let L := A.logic
  letI : IpmLogic Prop_ := L
  have hBase := hRo envCtx e hMem
  have hSlice := AtomSep.IPM.EnvsEntails.ptsTo_focus_ro_persG
    (Prop_ := Prop_) (base := A.symAddr envCtx e.sym + BitVec.ofInt 64 e.addend)
    (dq := .discarded) (bs := e.bytes) (off := (addend - e.addend).toNat) (len := w.bytes) hBound
  have hAddr :
      (A.symAddr envCtx e.sym + BitVec.ofInt 64 e.addend) +
        BitVec.ofNat 64 (addend - e.addend).toNat =
      A.symAddr envCtx e.sym + BitVec.ofInt 64 addend := by
    rw [BitVec.add_assoc, bitvec_ofInt_add_toNat_sub hLe]
  rw [hAddr] at hSlice
  exact L.entails_trans hBase hSlice

/-! ## 3. Constant Pure Op Encoding (`constOpOfBytes`) -/

/-- Encode `Val.decodeLE w bs` as a zero-argument constant `CorePureOp`. -/
@[expose] def constOpOfBytes (w : MemW) (bs : List (BitVec 8)) : CorePureOp :=
  match w with
  | .w8 => .const .w8 (bs.getD 0 0#8)
  | .w16 => .const .w16 (AsmCore.word16OfBytesLE bs 0)
  | .w32 => .const .w32 (AsmCore.word32OfBytesLE bs 0)
  | .w64 => .const .w64 (AsmCore.word64OfBytesLE bs 0)
  | .w128 => .const128 (AsmCore.word128OfBytesLE bs 0)

theorem evalCorePureOp_constOpOfBytes (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (w : MemW) (bs : List (BitVec 8)) :
    evalCorePureOp symAddr ab tls (constOpOfBytes w bs) [] = Val.decodeLE w bs := by
  cases w <;> rfl

/-! ## 4. Symbolic Address Resolution & Rodata Pass (`rodataPass`, `rodataPassForce`) -/

/-- Resolve `v` in `st` to a known 64-bit constant. -/
@[expose] def resolveConst64? (st : List Fact) (v : VarId) : Option (BitVec 64) :=
  match Fact.resolvePureOp? st v with
  | some (.const .w64 c, _) => some c
  | _ => none

/-- Resolve `v` in `st` to `(sym, addend)` across `symAddr` and 64-bit constant additions or
    subtractions, bounded by `fuel`. -/
@[expose] def resolveSymAddrAux (st : List Fact) : Nat → VarId → Option (SymId × Int)
  | 0, _ => none
  | fuel + 1, v =>
      match Fact.resolvePureOp? st v with
      | some (.symAddr sym addend, _) => some (sym, addend)
      | some (.bin .add .w64, [lhs, rhs]) =>
          match resolveConst64? st rhs with
          | some c =>
              match resolveSymAddrAux st fuel lhs with
              | some (sym, a1) => some (sym, a1 + c.toInt)
              | none => none
          | none =>
              match resolveConst64? st lhs with
              | some c =>
                  match resolveSymAddrAux st fuel rhs with
                  | some (sym, a1) => some (sym, a1 + c.toInt)
                  | none => none
              | none => none
      | some (.bin .sub .w64, [lhs, rhs]) =>
          match resolveConst64? st rhs with
          | some c =>
              match resolveSymAddrAux st fuel lhs with
              | some (sym, a1) => some (sym, a1 - c.toInt)
              | none => none
          | none => none
      | _ => none

/-- Resolve `v` in `st` to `(sym, addend)`. -/
@[expose] def resolveSymAddr? (st : List Fact) (v : VarId) : Option (SymId × Int) :=
  resolveSymAddrAux st (st.length + 1) v

private theorem resolveConst64_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId} {c : BitVec 64}
    (h : resolveConst64? st v = some c) :
    envGet env v = .int .w64 c := by
  unfold resolveConst64? at h
  split at h
  · rename_i c' _ hRes
    simp only [Option.some.injEq] at h
    subst h
    simpa [evalCorePureOp] using hv.resolvePureOp_eq hRes
  · cases h

private theorem resolveSymAddrAux_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) (fuel : Nat) {v : VarId} {sym : SymId} {addend : Int}
    (h : resolveSymAddrAux st fuel v = some (sym, addend)) :
    envGet env v = .int .w64 (symAddr sym + BitVec.ofInt 64 addend) := by
  induction fuel generalizing v sym addend with
  | zero => simp [resolveSymAddrAux] at h
  | succ fuel ih =>
      simp only [resolveSymAddrAux] at h
      split at h
      · rename_i s a _ hRes
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simpa [evalCorePureOp] using hv.resolvePureOp_eq hRes
      · rename_i lhs rhs hRes
        have hVal := hv.resolvePureOp_eq hRes
        split at h
        · rename_i c hRc
          split at h
          · rename_i s a1 hLs
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hL := ih hLs
            have hR := resolveConst64_eq hv hRc
            rw [hVal]
            simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hL, hR,
              Val.asInt_int]
            congr 1
            rw [BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
          · cases h
        · split at h
          · rename_i c hLc
            split at h
            · rename_i s a1 hRs
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have hL := resolveConst64_eq hv hLc
              have hR := ih hRs
              rw [hVal]
              simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt, List.getD,
                List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hL, hR,
                Val.asInt_int]
              congr 1
              rw [BitVec.add_comm c, BitVec.add_assoc, BitVec.ofInt_add, BitVec.ofInt_toInt]
            · cases h
          · cases h
      · rename_i lhs rhs hRes
        have hVal := hv.resolvePureOp_eq hRes
        split at h
        · rename_i c hRc
          split at h
          · rename_i s a1 hLs
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hL := ih hLs
            have hR := resolveConst64_eq hv hRc
            rw [hVal]
            simp only [evalCorePureOp, evalBinOp, envGetList, List.map, argAt, List.getD,
              List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, hL, hR,
              Val.asInt_int]
            congr 1
            rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_toInt,
              BitVec.sub_eq_add_neg, BitVec.add_assoc]
          · cases h
        · cases h
      · cases h

private theorem resolveSymAddr_eq {symAddr ab tls} {st : List Fact} {env : List Val}
    (hv : FactValid symAddr ab tls st env) {v : VarId} {sym : SymId} {addend : Int}
    (h : resolveSymAddr? st v = some (sym, addend)) :
    (envGet env v).as64 = symAddr sym + BitVec.ofInt 64 addend := by
  rw [resolveSymAddrAux_eq hv (st.length + 1) h]

/-- Per-operation step function for rodata constant folding. -/
@[expose] def rodataStepOp (ro : RodataTable) (st : List Fact) (op : Op) : Op × List Fact :=
  match op with
  | .load w addr =>
      match resolveSymAddr? st addr with
      | some (sym, addend) =>
          match RodataTable.lookup ro sym addend w with
          | some bs =>
              let pop := constOpOfBytes w bs
              (.pure pop [], .pureOp pop [] :: st)
          | none => (op, Fact.stepOp st op)
      | none => (op, Fact.stepOp st op)
  | _ => (op, Fact.stepOp st op)

/-- Unconditionally fold known rodata loads in `.erased` mode (including functions containing
    syscalls, whose soundness requires `SyscallPersFrame A .erased ctx`). -/
@[expose] def rodataPassForce (ro : RodataTable) (fn : V4Fn) : V4Fn :=
  if ro.isEmpty then fn
  else rewriteFnWithFacts (rodataStepOp ro) (fun _ t => t) fn

/-- Fold known rodata loads to pure constants in `.erased` mode when `ro` is non-empty and `fn`
    contains no syscalls; no-op in `.traced` mode (preserving `LeakEvent.memRead`). -/
@[expose] def rodataPass (lm : LeakModel) (ro : RodataTable) (fn : V4Fn) : V4Fn :=
  match lm with
  | .traced => fn
  | .erased =>
      if ro.isEmpty || fnHasSyscall fn then fn
      else rodataPassForce ro fn

/-! ## 5. Refinement Soundness (`rodataPass_refines`, `rodataPassForce_refines_with_syscall`) -/

private theorem rodataStepOp_hasSyscall (ro : RodataTable) (st : List Fact) (op : Op) :
    opHasSyscall (rodataStepOp ro st op).1 = opHasSyscall op := by
  cases op with
  | load w addr =>
      simp only [rodataStepOp]
      split
      · split <;> rfl
      · rfl
  | _ => rfl

private theorem rodataRewriteOps_hasSyscall (ro : RodataTable) (st : List Fact) (ops : List Op) :
    (rewriteOpsWithFacts (rodataStepOp ro) st ops).1.any opHasSyscall = ops.any opHasSyscall := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih =>
      simp only [rewriteOpsWithFacts, List.any_cons, rodataStepOp_hasSyscall, ih]

private theorem wpOps_rodataRewrite_refines {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (ro : RodataTable) (hRo : RodataCtxOk A ctx ro)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ops : List Op) (st : List Fact) (env : List Val) (k : List Val → Prop_)
    (hValid : FactValid (A.symAddr envCtx) ab (A.tlsBase cfg) st env)
    (hSys : ops.any opHasSyscall = false ∨
      ∀ nr args' k',
        A.logic.Entails (A.logic.sepConj (A.logic.pers ctx) (A.wpSyscall .erased cfg onExit nr args' k'))
          (A.wpSyscall .erased cfg onExit nr args' fun r => A.logic.sepConj (A.logic.pers ctx) (k' r))) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpOps A .erased envCtx cfg ab onExit
          (rewriteOpsWithFacts (rodataStepOp ro) st ops).1 env k))
      (wpOps A .erased envCtx cfg ab onExit ops env k) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  induction ops generalizing st env with
  | nil =>
      exact IpmLogic.sepConj_elim_right (L.pers ctx) (k env)
  | cons op rest ih =>
      have hOpSys : opHasSyscall op = false ∨
          ∀ nr args' k',
            L.Entails (L.sepConj (L.pers ctx) (A.wpSyscall .erased cfg onExit nr args' k'))
              (A.wpSyscall .erased cfg onExit nr args' fun r => L.sepConj (L.pers ctx) (k' r)) := by
        rcases hSys with hNo | hFr
        · left; simp only [List.any_cons, Bool.or_eq_false_iff] at hNo; exact hNo.1
        · right; exact hFr
      have hRestSys : rest.any opHasSyscall = false ∨
          ∀ nr args' k',
            L.Entails (L.sepConj (L.pers ctx) (A.wpSyscall .erased cfg onExit nr args' k'))
              (A.wpSyscall .erased cfg onExit nr args' fun r => L.sepConj (L.pers ctx) (k' r)) := by
        rcases hSys with hNo | hFr
        · left; simp only [List.any_cons, Bool.or_eq_false_iff] at hNo; exact hNo.2
        · right; exact hFr
      have hDefault :
          (rodataStepOp ro st op = (op, Fact.stepOp st op)) →
          L.Entails
            (L.sepConj (L.pers ctx)
              (wpOps A .erased envCtx cfg ab onExit
                (rewriteOpsWithFacts (rodataStepOp ro) st (op :: rest)).1 env k))
            (wpOps A .erased envCtx cfg ab onExit (op :: rest) env k) := by
        intro hEq
        simp only [rewriteOpsWithFacts, hEq, wpOps]
        refine L.entails_trans
          (frame_wpOp A .erased envCtx cfg ab onExit (L.pers ctx) op env _ hOpSys) ?_
        exact wpOp_stepFact_preserve A .erased envCtx cfg ab onExit op st env _ _ hValid
          fun env' hValid' => ih (Fact.stepOp st op) env' hValid' hRestSys
      cases op with
      | load w addr =>
          cases hRes : resolveSymAddr? st addr with
          | none =>
              exact hDefault (by simp [rodataStepOp, hRes])
          | some sa =>
              rcases sa with ⟨sym, addend⟩
              cases hLk : RodataTable.lookup ro sym addend w with
              | none =>
                  exact hDefault (by simp [rodataStepOp, hRes, hLk])
              | some bs =>
                  have hStep :
                      rodataStepOp ro st (.load w addr) =
                        (.pure (constOpOfBytes w bs) [], .pureOp (constOpOfBytes w bs) [] :: st) := by
                    simp [rodataStepOp, hRes, hLk]
                  simp only [rewriteOpsWithFacts, hStep, wpOps]
                  rw [wpOp_pure_erased_eq]
                  simp only [envGetList, List.map_nil, evalCorePureOp_constOpOfBytes]
                  have hAddr : (envGet env addr).as64 =
                      A.symAddr envCtx sym + BitVec.ofInt 64 addend :=
                    resolveSymAddr_eq hValid hRes
                  have hLen : bs.length = w.bytes := RodataTable.lookup_length hLk
                  have hPts : L.Entails (L.pers ctx)
                      (L.ptsTo ((envGet env addr).as64) .discarded bs) := by
                    rw [hAddr]
                    exact hRo.ptsTo_of_lookup envCtx hLk
                  have hValid' :
                      FactValid (A.symAddr envCtx) ab (A.tlsBase cfg)
                        (.pureOp (constOpOfBytes w bs) [] :: st)
                        (Val.decodeLE w bs :: env) :=
                    FactValid.cons (evalCorePureOp_constOpOfBytes _ _ _ w bs).symm hValid
                  have hCont := ih (.pureOp (constOpOfBytes w bs) [] :: st)
                    (Val.decodeLE w bs :: env) hValid' hRestSys
                  simp only [wpOp, A.emitLeak_erased, L.emp_sepConj]
                  refine L.entails_trans ?_ (L.sepOr_intro_left _ _)
                  refine L.entails_trans ?_ (L.sepExistsT_intro _ .discarded)
                  refine L.entails_trans ?_ (L.sepExistsT_intro _ bs)
                  refine L.pure_sepConj_intro_left hLen ?_
                  have hDup :
                      L.Entails
                        (L.sepConj (L.pers ctx)
                          (wpOps A .erased envCtx cfg ab onExit
                            (rewriteOpsWithFacts (rodataStepOp ro)
                              (.pureOp (constOpOfBytes w bs) [] :: st) rest).1
                            (Val.decodeLE w bs :: env) k))
                        (L.sepConj (L.pers ctx)
                          (L.sepConj (L.pers ctx)
                            (wpOps A .erased envCtx cfg ab onExit
                              (rewriteOpsWithFacts (rodataStepOp ro)
                                (.pureOp (constOpOfBytes w bs) [] :: st) rest).1
                              (Val.decodeLE w bs :: env) k))) := by
                    rw [← L.sepConj_assoc, ← L.pers_dup_box ctx]
                    exact L.entails_refl _
                  refine L.entails_trans hDup ?_
                  refine L.sepConj_mono hPts ?_
                  refine L.sepImp_intro ?_
                  exact L.entails_trans (L.sepConj_elim_left _ _) hCont
      | _ =>
          exact hDefault rfl

private theorem rodataPassForce_refines_gen {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (ro : RodataTable)
    (hRo : RodataCtxOk A ctx ro) (fn : V4Fn)
    (hSys : fnHasSyscall fn = false ∨ SyscallPersFrame A .erased ctx) :
    FnRefines A .erased ctx hPers (rodataPassForce ro fn) fn := by
  unfold rodataPassForce
  split
  · exact FnRefines.refl A .erased ctx hPers fn
  · have hSysHi :
        fnHasSyscall (rewriteFnWithFacts (rodataStepOp ro) (fun _ t => t) fn) = false ∨
          SyscallPersFrame A .erased ctx := by
      rcases hSys with hNo | hFr
      · left
        have hEq :
            fnHasSyscall (rewriteFnWithFacts (rodataStepOp ro) (fun _ t => t) fn) =
              fnHasSyscall fn := by
          simp only [fnHasSyscall, rewriteFnWithFacts, List.any_map]
          congr 1
          funext blk
          simp only [Function.comp_apply, blockHasSyscall, rewriteBlockWithFacts,
            rodataRewriteOps_hasSyscall]
        rw [hEq, hNo]
      · right; exact hFr
    refine of_block_equiv_ctx_gen A .erased ctx hPers hSysHi rfl ?_ ?_
    · intro blkId hNone
      simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_none_iff] at hNone
      exact hNone
    · intro blkId bHi hHi
      simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_some_iff] at hHi
      rcases hHi with ⟨bLo, hLo, rfl⟩
      refine ⟨bLo, hLo, ?_⟩
      intro envCtx cfg ab onExit jump post tailPost args
      have hBlkSys : bLo.ops.any opHasSyscall = false ∨
          ∀ nr args' k',
            A.logic.Entails
              (A.logic.sepConj (A.logic.pers ctx) (A.wpSyscall .erased cfg onExit nr args' k'))
              (A.wpSyscall .erased cfg onExit nr args' fun r =>
                A.logic.sepConj (A.logic.pers ctx) (k' r)) := by
        rcases hSys with hNo | hFr
        · left
          have hMem : bLo ∈ fn.blocks := List.mem_of_getElem? hLo
          cases hb : bLo.ops.any opHasSyscall with
          | false => rfl
          | true =>
              have hFnTrue : fnHasSyscall fn = true := by
                simp only [fnHasSyscall, List.any_eq_true]
                exact ⟨bLo, hMem, hb⟩
              rw [hNo] at hFnTrue
              cases hFnTrue
        · right; intro nr args' k'; exact hFr cfg onExit nr args' k'
      simpa [rewriteBlockWithFacts] using
        wpOps_rodataRewrite_refines A ctx ro hRo envCtx cfg ab onExit bLo.ops [] args.reverse
          (fun env' => wpTerm A .erased envCtx blkId jump post tailPost bLo.term env')
          (FactValid.nil _) hBlkSys

/-- Soundness of `rodataPass`: refines `fn` in both `.erased` and `.traced` modes under any
    persistent context satisfying `RodataCtxOk A ctx ro`. -/
theorem rodataPass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (ro : RodataTable)
    (hRo : RodataCtxOk A ctx ro) (fn : V4Fn) :
    FnRefines A lm ctx hPers (rodataPass lm ro fn) fn := by
  cases lm with
  | traced =>
      exact FnRefines.refl A .traced ctx hPers fn
  | erased =>
      simp only [rodataPass]
      split
      · exact FnRefines.refl A .erased ctx hPers fn
      · rename_i hNot
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hNot
        exact rodataPassForce_refines_gen A ctx hPers ro hRo fn (Or.inl hNot.2)

/-- Soundness of `rodataPassForce` on functions that may contain `Op.syscall`, assuming
    `SyscallPersFrame A .erased ctx`. -/
theorem rodataPassForce_refines_with_syscall {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hSys : SyscallPersFrame A .erased ctx)
    (ro : RodataTable) (hRo : RodataCtxOk A ctx ro) (fn : V4Fn) :
    FnRefines A .erased ctx hPers (rodataPassForce ro fn) fn :=
  rodataPassForce_refines_gen A ctx hPers ro hRo fn (Or.inr hSys)

private theorem rodataPassForce_refines_gen_term {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (ro : RodataTable)
    (hRo : RodataCtxOk A ctx ro) (fn : V4Fn)
    (hSys : fnHasSyscall fn = false ∨ SyscallPersFrame A .erased ctx) :
    FnRefinesTerm A .erased ctx hPers (rodataPassForce ro fn) fn := by
  unfold rodataPassForce
  split
  · exact FnRefinesTerm.refl A .erased ctx hPers fn
  · have hSysHi :
        fnHasSyscall (rewriteFnWithFacts (rodataStepOp ro) (fun _ t => t) fn) = false ∨
          SyscallPersFrame A .erased ctx := by
      rcases hSys with hNo | hFr
      · left
        have hEq :
            fnHasSyscall (rewriteFnWithFacts (rodataStepOp ro) (fun _ t => t) fn) =
              fnHasSyscall fn := by
          simp only [fnHasSyscall, rewriteFnWithFacts, List.any_map]
          congr 1
          funext blk
          simp only [Function.comp_apply, blockHasSyscall, rewriteBlockWithFacts,
            rodataRewriteOps_hasSyscall]
        rw [hEq, hNo]
      · right; exact hFr
    refine of_block_equiv_ctx_gen_term A .erased ctx hPers hSysHi rfl ?_ ?_
    · intro blkId hNone
      simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_none_iff] at hNone
      exact hNone
    · intro blkId bHi hHi
      simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_some_iff] at hHi
      rcases hHi with ⟨bLo, hLo, rfl⟩
      refine ⟨bLo, hLo, ?_⟩
      intro envCtx cfg ab onExit jump post tailPost args
      have hBlkSys : bLo.ops.any opHasSyscall = false ∨
          ∀ nr args' k',
            A.logic.Entails
              (A.logic.sepConj (A.logic.pers ctx) (A.wpSyscall .erased cfg onExit nr args' k'))
              (A.wpSyscall .erased cfg onExit nr args' fun r =>
                A.logic.sepConj (A.logic.pers ctx) (k' r)) := by
        rcases hSys with hNo | hFr
        · left
          have hMem : bLo ∈ fn.blocks := List.mem_of_getElem? hLo
          cases hb : bLo.ops.any opHasSyscall with
          | false => rfl
          | true =>
              have hFnTrue : fnHasSyscall fn = true := by
                simp only [fnHasSyscall, List.any_eq_true]
                exact ⟨bLo, hMem, hb⟩
              rw [hNo] at hFnTrue
              cases hFnTrue
        · right; intro nr args' k'; exact hFr cfg onExit nr args' k'
      simpa [rewriteBlockWithFacts] using
        wpOps_rodataRewrite_refines A ctx ro hRo envCtx cfg ab onExit bLo.ops [] args.reverse
          (fun env' => wpTerm A .erased envCtx blkId jump post tailPost bLo.term env')
          (FactValid.nil _) hBlkSys

/-- Total-correctness soundness (`FnRefinesTerm`) of `rodataPass` in both `.erased` and `.traced`
    modes under any persistent context satisfying `RodataCtxOk A ctx ro`. -/
theorem rodataPass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (ro : RodataTable)
    (hRo : RodataCtxOk A ctx ro) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (rodataPass lm ro fn) fn := by
  cases lm with
  | traced =>
      exact FnRefinesTerm.refl A .traced ctx hPers fn
  | erased =>
      simp only [rodataPass]
      split
      · exact FnRefinesTerm.refl A .erased ctx hPers fn
      · rename_i hNot
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hNot
        exact rodataPassForce_refines_gen_term A ctx hPers ro hRo fn (Or.inl hNot.2)

/-- Total-correctness soundness (`FnRefinesTerm`) of `rodataPassForce` on functions that may
    contain `Op.syscall`, assuming `SyscallPersFrame A .erased ctx`. -/
theorem rodataPassForce_refines_with_syscall_term {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hSys : SyscallPersFrame A .erased ctx)
    (ro : RodataTable) (hRo : RodataCtxOk A ctx ro) (fn : V4Fn) :
    FnRefinesTerm A .erased ctx hPers (rodataPassForce ro fn) fn :=
  rodataPassForce_refines_gen_term A ctx hPers ro hRo fn (Or.inr hSys)

private theorem rodataPassForce_refines_gen_partial {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (ro : RodataTable)
    (hRo : RodataCtxOk A ctx ro) (fn : V4Fn)
    (hSys : fnHasSyscall fn = false ∨ SyscallPersFrame A .erased ctx) :
    FnRefinesPartial A .erased ctx hPers (rodataPassForce ro fn) fn := by
  unfold rodataPassForce
  split
  · exact FnRefinesPartial.refl A .erased ctx hPers fn
  · have hSysHi :
        fnHasSyscall (rewriteFnWithFacts (rodataStepOp ro) (fun _ t => t) fn) = false ∨
          SyscallPersFrame A .erased ctx := by
      rcases hSys with hNo | hFr
      · left
        have hEq :
            fnHasSyscall (rewriteFnWithFacts (rodataStepOp ro) (fun _ t => t) fn) =
              fnHasSyscall fn := by
          simp only [fnHasSyscall, rewriteFnWithFacts, List.any_map]
          congr 1
          funext blk
          simp only [Function.comp_apply, blockHasSyscall, rewriteBlockWithFacts,
            rodataRewriteOps_hasSyscall]
        rw [hEq, hNo]
      · right; exact hFr
    refine of_block_equiv_ctx_gen_partial A .erased ctx hPers hSysHi rfl ?_ ?_
    · intro blkId hNone
      simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_none_iff] at hNone
      exact hNone
    · intro blkId bHi hHi
      simp only [rewriteFnWithFacts, List.getElem?_map, Option.map_eq_some_iff] at hHi
      rcases hHi with ⟨bLo, hLo, rfl⟩
      refine ⟨bLo, hLo, ?_⟩
      intro envCtx cfg ab onExit jump post tailPost args
      have hBlkSys : bLo.ops.any opHasSyscall = false ∨
          ∀ nr args' k',
            A.logic.Entails
              (A.logic.sepConj (A.logic.pers ctx) (A.wpSyscall .erased cfg onExit nr args' k'))
              (A.wpSyscall .erased cfg onExit nr args' fun r =>
                A.logic.sepConj (A.logic.pers ctx) (k' r)) := by
        rcases hSys with hNo | hFr
        · left
          have hMem : bLo ∈ fn.blocks := List.mem_of_getElem? hLo
          cases hb : bLo.ops.any opHasSyscall with
          | false => rfl
          | true =>
              have hFnTrue : fnHasSyscall fn = true := by
                simp only [fnHasSyscall, List.any_eq_true]
                exact ⟨bLo, hMem, hb⟩
              rw [hNo] at hFnTrue
              cases hFnTrue
        · right; intro nr args' k'; exact hFr cfg onExit nr args' k'
      simpa [rewriteBlockWithFacts] using
        wpOps_rodataRewrite_refines A ctx ro hRo envCtx cfg ab onExit bLo.ops [] args.reverse
          (fun env' => wpTerm A .erased envCtx blkId jump post tailPost bLo.term env')
          (FactValid.nil _) hBlkSys

/-- Partial-correctness soundness (`FnRefinesPartial`) of `rodataPass` in both `.erased` and
    `.traced` modes under any persistent context satisfying `RodataCtxOk A ctx ro`. -/
theorem rodataPass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) (ro : RodataTable)
    (hRo : RodataCtxOk A ctx ro) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (rodataPass lm ro fn) fn := by
  cases lm with
  | traced =>
      exact FnRefinesPartial.refl A .traced ctx hPers fn
  | erased =>
      simp only [rodataPass]
      split
      · exact FnRefinesPartial.refl A .erased ctx hPers fn
      · rename_i hNot
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hNot
        exact rodataPassForce_refines_gen_partial A ctx hPers ro hRo fn (Or.inl hNot.2)

/-- Partial-correctness soundness (`FnRefinesPartial`) of `rodataPassForce` on functions that may
    contain `Op.syscall`, assuming `SyscallPersFrame A .erased ctx`. -/
theorem rodataPassForce_refines_with_syscall_partial {Prop_ : Type} (A : V4Arch Prop_)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (hSys : SyscallPersFrame A .erased ctx)
    (ro : RodataTable) (hRo : RodataCtxOk A ctx ro) (fn : V4Fn) :
    FnRefinesPartial A .erased ctx hPers (rodataPassForce ro fn) fn :=
  rodataPassForce_refines_gen_partial A ctx hPers ro hRo fn (Or.inr hSys)

end ProofLib.V4.L2
