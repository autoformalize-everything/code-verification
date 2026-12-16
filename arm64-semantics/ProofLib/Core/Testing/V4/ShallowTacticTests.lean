/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import ProofLib.Core.V4
import ProofLib.Core.V4.Tactics
import ProofLib.Core.Testing.V4.CiscFixture
import ProofLib.Core.Testing.V4.OriginsTests

/-!
# ProofLib V4 Shallow Modules & Tactics Regression Suite (`ProofLib.Core.Testing.V4.ShallowTacticTests`)

Architecture-neutral (zero ISA imports) regression and microbenchmark suite exercising:
1. `CallSite` & `v4_call_with` (shallow `InstOk`, aliased immutable borrows, `fresh`/`consumed`, `interp`).
2. Single-pass `v4_call_with` on WP `.call`/`.callInd` + 16-call chained WP & shallow `v4_frame` benchmarks.
3. `v4_frame` & `v4_origin_rw` on concrete/symbolic shallow memory, `FdTable`, `PublicLayout`, and `L.Entails`.
4. `ShallowState` combinators, stream/FD syscalls, and multi-exit `RegionView`/`RegionLift` on `CiscFixture`.
5. `FlatFallback` (`FlatMap`, `FlatSlab`, `malloc`/`free`/`brk`/`mmap`, scoped `Origins` ↔ `FlatSlab` bridge).
6. `CtCallSite` & `v4_ct_call` (compositional CT summaries, sequential `++` traces, public-address discharge, fail-closed `.varTime`).
-/

namespace ProofLib.Core.Testing.V4.ShallowTacticTests

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Core.Testing.V4.CiscFixture ProofLib.Core.Testing.V4.OriginsTests

/-! ## Section 1: `CallSite` & `v4_call_with` (`InstOk`, Aliased Immutable Borrows, `fresh`/`consumed`, `interp`) -/

def immu1Summary : CallSummary Unit :=
  { params := [false], pre := fun _ _ _ => True, post := fun _ _ _ _ _ f => f = [] }
def mut1Summary : CallSummary Unit :=
  { params := [true], pre := fun _ _ _ => True, post := fun _ _ _ _ _ f => f = [] }
def roMutSummary : CallSummary Unit :=
  { params := [false, true], pre := fun _ _ _ => True, post := fun _ _ _ _ _ f => f = [] }
def roTwoMutSummary : CallSummary Unit :=
  { params := [false, true, true], pre := fun _ _ _ => True, post := fun _ _ _ _ _ f => f = [] }
def twoRoTwoMutSummary : CallSummary Unit :=
  { params := [false, false, true, true], pre := fun _ _ _ => True, post := fun _ _ _ _ _ f => f = [] }

theorem s1_memcmp_self_and_overlap_immut (st : MemState) (s : Slice) (oid : OriginId) :
    InstOk st memcmpSummary [s, s] ∧
    InstOk st memcmpSummary [⟨oid, 0, 16⟩, ⟨oid, 8, 16⟩] :=
  ⟨by v4_call_with, by v4_call_with⟩

theorem s1_immut_alias_pair_and_readSlice (st : MemState) (oid : OriginId)
    (h : InstOk st twoRoTwoMutSummary [⟨oid, 0, 16⟩, ⟨oid, 16, 16⟩, ⟨oid + 1, 0, 8⟩, ⟨oid + 2, 0, 8⟩]) :
    InstOk st twoRoTwoMutSummary [⟨oid, 0, 16⟩, ⟨oid, 0, 16⟩, ⟨oid + 1, 0, 8⟩, ⟨oid + 2, 0, 8⟩] ∧
    (st.readSlice ⟨oid, 0, 16⟩)[10]? = (st.readSlice ⟨oid, 8, 16⟩)[2]? := by
  refine ⟨?_, readSlice_same_origin_alias st (s₁ := ⟨oid, 0, 16⟩) (s₂ := ⟨oid, 8, 16⟩)
    rfl (by dsimp; omega) (by dsimp; omega) (by dsimp)⟩
  simpa using (InstOk.immut_alias_pair h (k := 0) (l := 1) rfl rfl rfl)

theorem s1_instOk_all_arity_patterns (st : MemState) (s0 s1 s2 s3 : Slice) (o : Origin)
    (hw0 : Writable st.origins s0) (hw1 : Writable st.origins s1)
    (hw2 : Writable st.origins s2) (hw3 : Writable st.origins s3)
    (hd01 : s0.disjoint s1) (hd02 : s0.disjoint s2) (hd03 : s0.disjoint s3)
    (hd12 : s1.disjoint s2) (hd13 : s1.disjoint s3) (hd23 : s2.disjoint s3)
    (ho : st.origins[0]? = some (some o)) (hmut : o.kind = .mut) (hnw : o.ext.NoWrap) :
    InstOk st immu1Summary [s0] ∧
    InstOk st mut1Summary [s0] ∧
    InstOk st memcpySummary [s0, s1] ∧
    InstOk st roMutSummary [s0, s1] ∧
    InstOk st roTwoMutSummary [s0, s1, s2] ∧
    InstOk st twoRoTwoMutSummary [s0, s1, s2, s3] ∧
    InstOk st freeMutSummary [Slice.fullOrigin 0 o.ext.len] := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> v4_call_with

theorem s1_instOk_preserved_writes_alloc_call (st : MemState) (s0 s1 : Slice)
    (oNew oFresh : Origin) (b0 b1 b2 bNew bFresh bOut : Bytes) (v : BitVec 64)
    (h : InstOk st roMutSummary [s0, s1]) (hne0 : s0.origin ≠ 9) (hne1 : s1.origin ≠ 9) :
    InstOk
      ((((st.writeOrigin 2 b0).writeSlice ⟨3, 0, 8⟩ b1).storeVal .w64 ⟨4, 0, 8⟩ (.int .w64 v)).applyCall
        [true, false] [⟨5, 0, 8⟩, ⟨6, 0, 8⟩] [b2, []] [] [])
      roMutSummary [s0, s1] ∧
    InstOk
      ((st.alloc oNew bNew).1.applyCall [true] [⟨9, 0, 8⟩] [bOut] [0] [(oFresh, bFresh)])
      roMutSummary [s0, s1] := by
  refine ⟨by v4_call_with h, InstOk.preserve_applyCall_untouched (InstOk.preserve_alloc h) ?_⟩
  intro k hk t ht s hs
  simp only [List.mem_singleton] at hk; subst hk
  simp only [List.getElem?_cons_zero, Option.some.injEq] at ht; subst ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> assumption

theorem s1_fresh_consumed_origins_and_wellSized (st : MemState) (o0 o1 oFresh : Origin)
    (bOut bFresh : Bytes) (hws : st.WellSized) (hLen : st.origins.length = 2)
    (ho0 : st.origins[0]? = some (some o0)) (ho1 : st.origins[1]? = some (some o1))
    (hOutLen : bOut.length = o1.ext.len) (hFreshLen : bFresh.length = oFresh.ext.len) :
    let st' := st.applyCall [false, true] [⟨0, 0, o0.ext.len⟩, Slice.fullOrigin 1 o1.ext.len]
      [[], bOut] [1] [(oFresh, bFresh)]
    st'.origins[0]? = some (some o0) ∧ st'.origins[1]? = some none ∧
    st'.origins[2]? = some (some oFresh) ∧ st'.WellSized := by
  intro st'
  have hlt0 : 0 < st.origins.length := by rw [hLen]; decide
  have hlt1 : (Slice.fullOrigin 1 o1.ext.len).origin < st.origins.length := by
    dsimp only [Slice.fullOrigin]; rw [hLen]; decide
  refine ⟨?_, applyCall_origins_consumed st _ _ _ _ _ (List.mem_singleton.mpr rfl) rfl hlt1, ?_, ?_⟩
  · rw [applyCall_origins_untouched st _ _ _ _ _ hlt0]
    · exact ho0
    · intro k hk s hs
      simp only [List.mem_singleton] at hk; subst hk
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hs; subst hs
      dsimp only [Slice.fullOrigin]; decide
  · simpa [hLen] using applyCall_origins_fresh st [false, true]
      [⟨0, 0, o0.ext.len⟩, Slice.fullOrigin 1 o1.ext.len] [[], bOut] [1] [(oFresh, bFresh)]
      (j := 0) (o := oFresh) (bs := bFresh) rfl
  · v4_call_with hws
    · intro k s out hp hσ hout
      rcases k with _ | (_ | _) <;> simp at hp
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hσ hout
      subst hσ; subst hout
      refine ⟨hOutLen, fun o ho => ?_⟩
      dsimp only [Slice.fullOrigin] at ho ⊢; rw [ho1] at ho; cases ho; omega
    · intro p hp; simp only [List.mem_singleton] at hp; subst hp; exact hFreshLen

section PolyInterpSection

variable {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]

theorem s1_interp_fresh_and_consume (st : MemState) (s0 s1 s : Slice) (o : Origin)
    (fresh : List (Origin × Bytes)) (ho : st.origins[s.origin]? = some (some o)) (outs : List Bytes) :
    L.Entails (L.sepConj (interp (L := L) st) (interpFresh (L := L) fresh))
      (interp (L := L) (st.applyCall [false, false] [s0, s1] [[], []] [] fresh)) ∧
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo o.ext.base o.kind.dq (st.bytes s.origin))
        (interp (L := L) (st.applyCall [true] [s] outs [0] []))) :=
  ⟨by v4_call_with, by v4_call_with⟩

theorem s1_interp_ro_mut_of_instOk {st : MemState} {addrRo addrMut : BitVec 64} {nRo nMut : Nat}
    {sRo sMut : Slice} {oRo : Origin}
    (hinst : InstOk st roMutSummary [sRo, sMut])
    (hoRo : st.origins[sRo.origin]? = some (some oRo))
    (hresRo : Resolves st.origins addrRo nRo sRo)
    (hresMut : Resolves st.origins addrMut nMut sMut) (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = nMut))
              (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                (L.sepImp (L.ptsTo addrMut .full newBs)
                  (interp (L := L) (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] []))))))) := by
  v4_call_with hinst

theorem s1_interp_two_mut {st : MemState} {addrRo addr1 addr2 : BitVec 64} {nRo n1 n2 : Nat}
    {sRo s1 s2 : Slice} {oRo : Origin}
    (hoRo : st.origins[sRo.origin]? = some (some oRo)) (hresRo : Resolves st.origins addrRo nRo sRo)
    (hw1 : Writable st.origins s1) (hres1 : Resolves st.origins addr1 n1 s1)
    (hw2 : Writable st.origins s2) (hres2 : Resolves st.origins addr2 n2 s2)
    (hws : st.WellSized) (hne01 : sRo.origin ≠ s1.origin) (hne02 : sRo.origin ≠ s2.origin)
    (hne12 : s1.origin ≠ s2.origin) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo addr1 .full (st.readSlice s1))
          (L.sepConj (L.ptsTo addr2 .full (st.readSlice s2))
            (L.sepForallT fun newBs1 : Bytes =>
              L.sepForallT fun newBs2 : Bytes =>
                L.sepImp (L.pure (newBs1.length = n1 ∧ newBs2.length = n2))
                  (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                    (L.sepImp (L.ptsTo addr1 .full newBs1)
                      (L.sepImp (L.ptsTo addr2 .full newBs2)
                        (interp (L := L) (st.applyCall [false, true, true] [sRo, s1, s2]
                          [[], newBs1, newBs2] [] []))))))))) := by
  v4_call_with

end PolyInterpSection

/-- Overlapping mutable slices are provably rejected by `InstOk`. -/
theorem s1_overlapping_mut_rejected (st : MemState) :
    ¬ InstOk st memcpySummary [⟨0, 0, 8⟩, ⟨0, 4, 8⟩] := by
  intro ⟨_, _, hdisj, _, _⟩
  have h := hdisj 0 1 ⟨0, 0, 8⟩ ⟨0, 4, 8⟩ (by decide) rfl rfl (Or.inl rfl)
  simp at h

-- Negative `#guard_msgs` check: `v4_call_with` leaves the invalid disjointness subgoal unsolved.
/--
error: unsolved goals
case hd01
st : MemState
hw : Writable st.origins { origin := 0, off := 0, len := 8 }
⊢ { origin := 0, off := 0, len := 8 }.disjoint { origin := 0, off := 4, len := 8 }
-/
#guard_msgs in
example (st : MemState) (hw : Writable st.origins ⟨0, 0, 8⟩) :
    InstOk st memcpySummary [⟨0, 0, 8⟩, ⟨0, 4, 8⟩] := by
  v4_call_with

/-! ## Section 2: Single-Pass `v4_call_with` on WP `.call`/`.callInd` + 16-Call Chain Microbenchmark -/

section WpCallAndBench

variable {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)

theorem s2_wpOps_and_wpOp_direct_indirect_calls
    (lm : LeakModel) (envCtx : (ciscArch L).EnvCtx) (cfg : CiscCallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (spec : V4CallSpec Prop_) (F : Prop_) (tgt x : BitVec 64) (rest : List Op)
    (k : List Val → Prop_)
    (hCall : (ciscArch L).hasCall envCtx 7 0 spec)
    (hCallInd : (ciscArch L).hasCallInd envCtx tgt 0 spec)
    (hAfterDir : ∀ rets : List Val,
      L.Entails (L.sepConj (spec.post [.int .w64 x] rets) F)
        (wpOps (ciscArch L) lm envCtx cfg ab onExit rest (rets.reverse ++ [.int .w64 x]) k))
    (hAfterIndE : ∀ rets : List Val,
      L.Entails (L.sepConj (spec.post [.int .w64 x] rets) F)
        (wpOps (ciscArch L) .erased envCtx cfg ab onExit rest
          (rets.reverse ++ [.int .w64 tgt, .int .w64 x]) k))
    (hAfterIndT : ∀ rets : List Val,
      L.Entails (L.sepConj (spec.post [.int .w64 x] rets) F)
        (wpOps (ciscArch L) .traced envCtx cfg ab onExit rest
          (rets.reverse ++ [.int .w64 tgt, .int .w64 x]) k))
    (hk1 : ∀ rets : List Val, L.Entails (L.sepConj (spec.post [.int .w64 x] rets) F)
      (k (rets.reverse ++ [.int .w64 x])))
    (hk2 : ∀ rets : List Val, L.Entails (L.sepConj (spec.post [.int .w64 x] rets) F)
      (k (rets.reverse ++ [.int .w64 tgt, .int .w64 x]))) :
    L.Entails (L.sepConj (spec.pre [.int .w64 x]) F)
      (wpOps (ciscArch L) lm envCtx cfg ab onExit (.call 7 0 [0] :: rest) [.int .w64 x] k) ∧
    L.Entails (L.sepConj (spec.pre [.int .w64 x]) F)
      (wpOps (ciscArch L) .erased envCtx cfg ab onExit (.callInd 0 0 [1] :: rest)
        [.int .w64 tgt, .int .w64 x] k) ∧
    L.Entails
      (L.sepConj ((ciscArch L).emitLeak .traced (.indTarget tgt)) (L.sepConj (spec.pre [.int .w64 x]) F))
      (wpOps (ciscArch L) .traced envCtx cfg ab onExit (.callInd 0 0 [1] :: rest)
        [.int .w64 tgt, .int .w64 x] k) ∧
    L.Entails (L.sepConj (spec.pre [.int .w64 x]) F)
      (wpOp (ciscArch L) .erased envCtx cfg ab onExit (.call 7 0 [0]) [.int .w64 x] k) ∧
    L.Entails (L.sepConj (spec.pre [.int .w64 x]) F)
      (wpOp (ciscArch L) .erased envCtx cfg ab onExit (.callInd 0 0 [1])
        [.int .w64 tgt, .int .w64 x] k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · v4_call_with hCall with F
    case pre => exact L.entails_refl _
    case cont => exact hAfterDir
  · v4_call_with hCallInd with F
    case pre => exact L.entails_refl _
    case cont => exact hAfterIndE
  · v4_call_with hCallInd with F
    case pre => exact L.entails_refl _
    case cont => exact hAfterIndT
  · v4_call_with hCall with F
    case pre => exact L.entails_refl _
    case cont => exact hk1
  · v4_call_with hCallInd with F
    case pre => exact L.entails_refl _
    case cont => exact hk2

/-- 16-call chained WP microbenchmark on `CiscFixture.ciscArch` with 4 decoy spatial frame atoms
    under default heartbeat limits. -/
theorem bench_v4_call_with_16_chained_calls
    (lm : LeakModel) (envCtx : (ciscArch L).EnvCtx) (cfg : CiscCallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (stage : Nat → List Val → Prop_) (F1 F2 F3 F4 : Prop_) (x0 : BitVec 64)
    (k : List Val → Prop_)
    (hCalls : ∀ i : Nat, (ciscArch L).hasCall envCtx i 0
      { cc := 0, pre := fun args => stage i args, post := fun _ rets => stage (i + 1) rets })
    (hStep : ∀ (i : Nat) (r env : List Val),
      L.Entails (stage i r) (stage i [envGet (r.reverse ++ env) 0]))
    (hPost : ∀ env r16 : List Val,
      L.Entails (L.sepConj (stage 16 r16) (L.sepConj F1 (L.sepConj F2 (L.sepConj F3 F4))))
        (k (r16.reverse ++ env))) :
    let F := L.sepConj F1 (L.sepConj F2 (L.sepConj F3 F4))
    let ops : List Op :=
      [ .call 0 0 [0],  .call 1 0 [0],  .call 2 0 [0],  .call 3 0 [0],
        .call 4 0 [0],  .call 5 0 [0],  .call 6 0 [0],  .call 7 0 [0],
        .call 8 0 [0],  .call 9 0 [0],  .call 10 0 [0], .call 11 0 [0],
        .call 12 0 [0], .call 13 0 [0], .call 14 0 [0], .call 15 0 [0] ]
    L.Entails (L.sepConj (stage 0 [.int .w64 x0]) F)
      (wpOps (ciscArch L) lm envCtx cfg ab onExit ops [.int .w64 x0] k) := by
  intro F ops
  have h0 := hCalls 0;  have h1 := hCalls 1;  have h2 := hCalls 2;  have h3 := hCalls 3
  have h4 := hCalls 4;  have h5 := hCalls 5;  have h6 := hCalls 6;  have h7 := hCalls 7
  have h8 := hCalls 8;  have h9 := hCalls 9;  have h10 := hCalls 10; have h11 := hCalls 11
  have h12 := hCalls 12; have h13 := hCalls 13; have h14 := hCalls 14; have h15 := hCalls 15
  dsimp only [ops]
  v4_call_with h0 with F;  · exact L.entails_refl _
  intro r1;  v4_call_with h1 with F;  · exact L.sepConj_mono (hStep 1 r1 _) (L.entails_refl _)
  intro r2;  v4_call_with h2 with F;  · exact L.sepConj_mono (hStep 2 r2 _) (L.entails_refl _)
  intro r3;  v4_call_with h3 with F;  · exact L.sepConj_mono (hStep 3 r3 _) (L.entails_refl _)
  intro r4;  v4_call_with h4 with F;  · exact L.sepConj_mono (hStep 4 r4 _) (L.entails_refl _)
  intro r5;  v4_call_with h5 with F;  · exact L.sepConj_mono (hStep 5 r5 _) (L.entails_refl _)
  intro r6;  v4_call_with h6 with F;  · exact L.sepConj_mono (hStep 6 r6 _) (L.entails_refl _)
  intro r7;  v4_call_with h7 with F;  · exact L.sepConj_mono (hStep 7 r7 _) (L.entails_refl _)
  intro r8;  v4_call_with h8 with F;  · exact L.sepConj_mono (hStep 8 r8 _) (L.entails_refl _)
  intro r9;  v4_call_with h9 with F;  · exact L.sepConj_mono (hStep 9 r9 _) (L.entails_refl _)
  intro r10; v4_call_with h10 with F; · exact L.sepConj_mono (hStep 10 r10 _) (L.entails_refl _)
  intro r11; v4_call_with h11 with F; · exact L.sepConj_mono (hStep 11 r11 _) (L.entails_refl _)
  intro r12; v4_call_with h12 with F; · exact L.sepConj_mono (hStep 12 r12 _) (L.entails_refl _)
  intro r13; v4_call_with h13 with F; · exact L.sepConj_mono (hStep 13 r13 _) (L.entails_refl _)
  intro r14; v4_call_with h14 with F; · exact L.sepConj_mono (hStep 14 r14 _) (L.entails_refl _)
  intro r15; v4_call_with h15 with F; · exact L.sepConj_mono (hStep 15 r15 _) (L.entails_refl _)
  intro r16; exact hPost _ r16

end WpCallAndBench

/-- 16-call stacked `applyCall` shallow `v4_frame` benchmark on a free `st0 : MemState`:
    closes 3 untouched origins and `origins` equality in a single `v4_frame` call. -/
theorem bench_v4_frame_16_stacked_calls (st0 : MemState)
    (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 : Bytes) :
    let st1  := st0.applyCall [false, true] [⟨0, 0, 8⟩, ⟨3, 0, 8⟩] [[], b1] [] []
    let st2  := st1.applyCall [true, false] [⟨4, 0, 8⟩, ⟨1, 0, 8⟩] [b2, []] [] []
    let st3  := st2.applyCall [false, true] [⟨2, 0, 8⟩, ⟨5, 0, 8⟩] [[], b3] [] []
    let st4  := st3.applyCall [true, false] [⟨6, 0, 8⟩, ⟨0, 0, 8⟩] [b4, []] [] []
    let st5  := st4.applyCall [false, true, true] [⟨1, 0, 8⟩, ⟨3, 0, 8⟩, ⟨7, 0, 8⟩] [[], b5, b6] [] []
    let st6  := st5.applyCall [true, false] [⟨4, 4, 4⟩, ⟨2, 0, 8⟩] [b7, []] [] []
    let st7  := st6.applyCall [false, true] [⟨0, 0, 8⟩, ⟨5, 0, 8⟩] [[], b8] [] []
    let st8  := st7.applyCall [true, false] [⟨6, 0, 8⟩, ⟨1, 0, 8⟩] [b9, []] [] []
    let st9  := st8.applyCall [false, true] [⟨2, 0, 8⟩, ⟨7, 0, 8⟩] [[], b10] [] []
    let st10 := st9.applyCall [true, false] [⟨3, 0, 8⟩, ⟨0, 0, 8⟩] [b11, []] [] []
    let st11 := st10.applyCall [false, true] [⟨1, 0, 8⟩, ⟨4, 0, 8⟩] [[], b12] [] []
    let st12 := st11.applyCall [true, false] [⟨5, 0, 8⟩, ⟨2, 0, 8⟩] [b13, []] [] []
    let st13 := st12.applyCall [false, true] [⟨0, 0, 8⟩, ⟨6, 0, 8⟩] [[], b14] [] []
    let st14 := st13.applyCall [true, false] [⟨7, 0, 8⟩, ⟨1, 0, 8⟩] [b15, []] [] []
    let st15 := st14.applyCall [false, false] [⟨0, 0, 8⟩, ⟨2, 0, 8⟩] [[], []] [] []
    let st16 := st15.applyCall [false, true] [⟨1, 0, 8⟩, ⟨3, 0, 8⟩] [[], b16] [] []
    st16.readOrigin 0 = st0.readOrigin 0 ∧ st16.readOrigin 1 = st0.readOrigin 1 ∧
    st16.readOrigin 2 = st0.readOrigin 2 ∧ st16.origins = st0.origins := by
  intro st1 st2 st3 st4 st5 st6 st7 st8 st9 st10 st11 st12 st13 st14 st15 st16
  v4_frame

/-! ## Section 3: `v4_frame` & `v4_origin_rw` -/

theorem s3_v4_frame_symbolic_readOrigin_and_readSlice
    (st : MemState) (oid wOid freeId : OriginId) (s : Slice) (oNew : Origin)
    (b1 b2 b3 : Bytes) (v : BitVec 64)
    (hne1 : oid ≠ wOid) (hne2 : s.origin ≠ wOid)
    (hlt1 : oid < st.origins.length) (hlt2 : s.origin < st.origins.length) :
    let st1 := (((st.writeOrigin wOid b1).storeVal .w64 ⟨wOid, 0, 8⟩ (.int .w64 v)).alloc oNew b2).1.free freeId
    st1.readOrigin oid = st.readOrigin oid ∧
    st1.readSlice s = st.readSlice s ∧
    (st.applyCall [true, false] [⟨wOid, 0, 8⟩, ⟨oid, 0, 8⟩] [b3, []] [] []).readOrigin oid = st.readOrigin oid ∧
    (st.applyCall [true, false] [⟨wOid, 0, 8⟩, ⟨oid, 0, 8⟩] [b3, []] [] []).readSlice s = st.readSlice s := by
  intro st1; dsimp only [st1]
  refine ⟨by v4_frame, by v4_frame, ?_, ?_⟩
  · apply readOrigin_applyCall_immut st _ _ _ _ _ hlt1
    intro k t ht heq; rcases k with _ | _ | _ <;> simp at ht
    · subst ht; exact absurd heq.symm hne1
    · rfl
  · apply readSlice_applyCall_immut st _ _ _ _ _ hlt2
    intro k t ht heq; rcases k with _ | _ | _ <;> simp at ht
    · subst ht; exact absurd heq.symm hne2
    · rfl

theorem s3_v4_frame_predicates_fdTable_publicLayout
    (st st₂ : MemState) (s : Slice) (addr : BitVec 64) (n : Nat) (oNew : Origin)
    (b1 b2 bNew : Bytes) (v : BitVec 64)
    (tbl : FdTable) (fs : FdStream) (data : Bytes) (count newPos : Nat)
    (hw : Writable st.origins s) (hres : Resolves st.origins addr n s)
    (hws : st.WellSized) (hne : s.origin ≠ 9) (hNewLen : bNew.length = oNew.ext.len)
    (hlay : PublicLayout st.origins st₂.origins) :
    let st1 := (((st.writeOrigin 9 b1).storeVal .w64 ⟨9, 0, 8⟩ (.int .w64 v)).alloc oNew bNew).1
    let st2 := (st1.free 9).applyCall [false, true] [s, ⟨9, 0, 8⟩] [[], b2] [] []
    Writable st2.origins s ∧
    Resolves st2.origins addr n s ∧
    ((st.alloc oNew bNew).1.free 0).WellSized ∧
    ((((((tbl.openFd 3#32 fs).writeFd 3#32 data).1.seekFd 3#32 newPos).readFd 3#32 count).1.closeFd 3#32) 1#32) =
      tbl 1#32 ∧
    PublicLayout (st.writeOrigin 0 b1).origins (st₂.writeOrigin 1 b2).origins := by
  intro st1 st2
  v4_frame

section PolyV4FrameSection

variable {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]

theorem s3_v4_frame_sepConj_and_interpWorld {S : Type} (spec : ShallowState S Prop_)
    (A B C P Q : Prop_) (w : WorldState S) (m' : MemState) (u' : S)
    (h : L.Entails P Q)
    (hm : L.Entails (interp (L := L) w.mem) (interp (L := L) m'))
    (hu : L.Entails (spec.interpState w.user) (spec.interpState u')) :
    L.Entails (L.sepConj A (L.sepConj P (L.sepConj B C)))
      (L.sepConj C (L.sepConj A (L.sepConj Q B))) ∧
    L.Entails (interpWorld (L := L) spec w) (interpWorld (L := L) spec (w.withMem m')) ∧
    L.Entails (interpWorld (L := L) spec w) (interpWorld (L := L) spec (w.withUser u')) :=
  ⟨by v4_frame [h], by v4_frame [hm], by v4_frame [hu]⟩

end PolyV4FrameSection

theorem s3_v4_origin_rw_goal_at_hyp_star_and_readback
    (st : MemState) (b0 b1 b2 : Bytes) (sRo : Slice)
    (hlt0 : 0 < st.origins.length) (hlt1 : 1 < st.origins.length) (hlt2 : 2 < st.origins.length)
    (hlen0 : (st.bytes 0).length = 8) (hlen1 : (st.bytes 1).length = 8) (hlen2 : (st.bytes 2).length = 16)
    (hne12 : (1 : OriginId) ≠ 2) (hEq : b1 = b0)
    (h : (st.applyCall [false, true] [sRo, Slice.fullOrigin 1 8] [[], b1] [] []).readOrigin 1 = b2) :
    (st.applyCall [false, true, true]
      [sRo, Slice.fullOrigin 1 8, Slice.fullOrigin 2 16] [[], b1, b2] [] []).readOrigin 2 = b0 ∧
    (st.applyCall [true] [Slice.fullOrigin 0 8] [b1] [] []).readOrigin 0 = b0 ∧
    (st.applyCall [true, false] [Slice.fullOrigin 0 8, sRo] [b1, []] [] []).readOrigin 0 = b0 ∧
    (st.applyCall [false, true, true]
      [sRo, Slice.fullOrigin 1 8, Slice.fullOrigin 2 16] [[], b1, b2] [] []).readOrigin 1 = b0 := by
  v4_origin_rw [hEq] at h
  v4_origin_rw [hEq] at *
  exact ⟨h.symm, trivial, trivial, trivial⟩

theorem s3_v4_origin_rw_preserves_interp_and_wpOps {Prop_ : Type}
    (L : AtomSep.IPM.IpmLogic Prop_) (envCtx : (ciscArch L).EnvCtx) (cfg : CiscCallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (st : MemState) (b : Bytes) (ops : List Op) (env : List Val) (k : Bytes → List Val → Prop_)
    (h : L.Entails (interp (L := L) st) (wpOps (ciscArch L) .erased envCtx cfg ab onExit ops env (k b))) :
    L.Entails (interp (L := L) st)
      (wpOps (ciscArch L) .erased envCtx cfg ab onExit ops env (k ((st.writeOrigin 0 b).readOrigin 0))) := by
  v4_origin_rw
  exact h

/-! ## Section 4: `ShallowState`, Stream/FD Syscalls, & Multi-Exit `RegionView` (on `CiscFixture`) -/

section ShallowStateSection

variable {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]

theorem s4_shallowState_combinators {S₁ S₂ S₃ T : Type}
    (A : ShallowState S₁ Prop_) (B : ShallowState S₂ Prop_) (C : ShallowState S₃ Prop_)
    (f : T → S₁) (inv : S₁ → Prop) (m m' : MemState) (s₁ s₁' : S₁) (s₂ : S₂) (s₃ : S₃) (t : T)
    (hA : L.Entails (interpWorld (L := L) A ⟨m, s₁⟩) (interpWorld (L := L) A ⟨m', s₁'⟩))
    (hInv : inv s₁) :
    interpWorld (L := L) (ShallowState.unit (L := L)) ⟨m, ()⟩ = interp (L := L) m ∧
    interpWorld (L := L) (ShallowState.prod (ShallowState.prod A B) C) ⟨m, ((s₁, s₂), s₃)⟩ =
      interpWorld (L := L) (ShallowState.prod A (ShallowState.prod B C)) ⟨m, (s₁, (s₂, s₃))⟩ ∧
    interpWorld (L := L) (A.map f) ⟨m, t⟩ = interpWorld (L := L) A ⟨m, f t⟩ ∧
    L.Entails (interpWorld (L := L) (ShallowState.prod A B) ⟨m, (s₁, s₂)⟩)
      (interpWorld (L := L) (ShallowState.prod A B) ⟨m', (s₁', s₂)⟩) ∧
    L.Entails (interpWorld (L := L) A ⟨m, s₁⟩) (interpWorld (L := L) (A.withPure inv) ⟨m, s₁⟩) :=
  ⟨interpWorld_unit_eq _, interpWorld_prod_assoc A B C m s₁ s₂ s₃,
   interpWorld_map_eq f A ⟨m, t⟩, interpWorld_prod_frame_left A B s₂ hA,
   interpWorld_withPure_intro inv A hInv⟩

theorem s4_fdTable_stream_ops (tbl : FdTable) (s : FdStream) (data : Bytes)
    (hfd : tbl 1#32 = some s) (hOpen : s.closed = false) (hWrite : s.writable = true)
    (hRead : s.readable = true) (hEof : s.pos = s.buf.length) :
    (tbl.writeFd 1#32 data).1 1#32 =
      some { s with pos := s.buf.length + data.length, buf := s.buf ++ data } ∧
    (tbl.writeFd 1#32 data).2 = data.length ∧
    (tbl.readFd 1#32 4).2.length = min 4 (s.buf.length - s.pos) ∧
    (tbl.seekFd 1#32 0) 1#32 = some { s with pos := 0 } ∧
    (tbl.writeFd 1#32 data).1 2#32 = tbl 2#32 := by
  have hw := writeFd_append_eq (tbl := tbl) (fd := 1#32) data hfd hOpen hWrite hEof
  exact ⟨hw.1, hw.2, readFd_chunk_length 4 hfd hOpen hRead, seekFd_eq 0 hfd hOpen, by v4_frame⟩

/-- Shallow `write` (`nr = 1#64`) and `read` (`nr = 0#64`) syscall transitions on `FdTable`. -/
def ciscWriteFdTransition (data : Bytes) : SyscallTransition FdTable CiscDivW :=
  { nr := 1#64, pre := fun args _ => args.length = 6
    step := fun _ w => let r := w.user.writeFd 1#32 data; (.int .w64 (BitVec.ofNat 64 r.2), ⟨w.mem, r.1⟩, []) }

def ciscReadFdTransition (count : Nat) : SyscallTransition FdTable CiscDivW :=
  { nr := 0#64, pre := fun args _ => args.length = 6
    step := fun _ w => let r := w.user.readFd 0#32 count; (.int .w64 (BitVec.ofNat 64 r.2.length), ⟨w.mem, r.1⟩, []) }

theorem s4_ciscArch_write_read_syscall_transitions {S₂ : Type}
    (lm : LeakModel) (cfg : CiscCallCfg)
    (specFd : ShallowState FdTable Prop_) (specExtra : ShallowState S₂ Prop_)
    (data : Bytes) (count : Nat)
    (hWriteSound : (ciscWriteFdTransition data).Sound (ciscArch L) lm cfg specFd)
    (hReadSound : (ciscReadFdTransition count).Sound (ciscArch L) lm cfg specFd)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect CiscDivW) → Prop)
    (args : List Val) (hArgs : args.length = 6)
    (w : WorldState (FdTable × S₂)) (F : Prop_) (k : Val → Prop_)
    (hPostWrite :
      L.Entails
        (L.sepConj (interpWorld (L := L) (ShallowState.prod (L := L) specFd specExtra)
          ⟨w.mem, ((w.user.1.writeFd 1#32 data).1, w.user.2)⟩) F)
        (k (.int .w64 (BitVec.ofNat 64 (w.user.1.writeFd 1#32 data).2))))
    (hPostRead :
      L.Entails
        (L.sepConj (interpWorld (L := L) specFd ⟨w.mem, (w.user.1.readFd 0#32 count).1⟩) F)
        (k (.int .w64 (BitVec.ofNat 64 (w.user.1.readFd 0#32 count).2.length)))) :
    L.Entails
      (L.sepConj (interpWorld (L := L) (ShallowState.prod (L := L) specFd specExtra) w) F)
      ((ciscArch L).wpSyscall lm cfg onExit 1#64 args k) ∧
    L.Entails
      (L.sepConj (interpWorld (L := L) specFd ⟨w.mem, w.user.1⟩) F)
      ((ciscArch L).wpSyscall lm cfg onExit 0#64 args k) :=
  ⟨wpSyscall_of_shallowTransition_frame_user (A := ciscArch L) specExtra hWriteSound hArgs hPostWrite,
   wpSyscall_of_shallowTransition (A := ciscArch L) hReadSound hArgs hPostRead⟩

/-- Two-exit countdown loop `V4Fn` on `CiscFixture` (`cc := 1`, params `[cnt, bad]`). -/
def twoExitLoopFn : V4Fn where
  cc := 1; entry := 0
  blocks :=
    [ { params := [.int .w64, .int .w64]
        ops := [.pure (.const .w64 0#64) [], .pure (.cmp .eq .w64) [2, 0]]
        term := .condBr 0 2 [] 1 [3, 2] },
      { params := [.int .w64, .int .w64]
        ops := [.pure (.cmp .eq .w64) [1, 0], .pure (.const .w64 1#64) [], .pure (.bin .sub .w64) [3, 0]]
        term := .condBr 2 3 [] 0 [0, 3] },
      { params := [], ops := [.pure (.const .w64 0#64) []], term := .ret [0] },
      { params := [], ops := [.pure (.const .w64 1#64) []], term := .ret [0] } ]

theorem s4_twoExitLoopFn_wf : ciscFnWf twoExitLoopFn = true := by decide

theorem s4_regionLift_two_exit_loop_seq_frame_and_wpFn {S₂ : Type}
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect (ciscArch L).DivW) → Prop)
    (spec₂ : ShallowState S₂ Prop_) (inv₂ : S₂ → Prop)
    (n0 bad0 : BitVec 64) (w0 : WorldState (Unit × S₂)) (F0 : Prop_) (hInv0 : inv₂ w0.user.2)
    (hDone : ∀ (w : WorldState Unit) (F : Prop_),
      L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w) F) (post [.int .w64 0#64]))
    (hAbort : ∀ (w : WorldState Unit) (F : Prop_),
      L.Entails (L.sepConj (interpWorld (L := L) (ShallowState.unit (L := L)) w) F) (post [.int .w64 1#64])) :
    let spec₁ := ShallowState.unit (L := L)
    let rvLoop : RegionView := { entry := 0, bodyBlocks := [0, 1], exits := [2, 3] }
    rvLoop.wf ∧
    L.Entails
      (L.sepConj (interpWorld (L := L) (ShallowState.prod (L := L) spec₁ spec₂) w0) F0)
      (wpFn (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit [.int .w64 n0, .int .w64 bad0]) := by
  intro spec₁ rvLoop
  have hEmpL : ∀ P : Prop_, (ciscArch L).logic.sepConj (ciscArch L).logic.emp P = P := fun P => by
    rw [(ciscArch L).logic.sepConj_comm, (ciscArch L).logic.sepConj_emp]
  have hLoopWf : rvLoop.wf := by
    refine ⟨by decide, fun b hb => ?_⟩
    simp only [rvLoop, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    rcases hb with rfl | rfl <;> decide
  have hHeaderStep : ∀ m : Nat,
      RegionLift (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit spec₁
        { entry := 0, bodyBlocks := [0], exits := [1, 2] }
        (fun args _ => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad] ∧ n.toNat = m)
        (fun b args' _ => (b = 2 ∧ args' = []) ∨
          (b = 1 ∧ ∃ n bad : BitVec 64, args' = [.int .w64 n, .int .w64 bad] ∧ n.toNat = m ∧ n ≠ 0#64)) := by
    intro m
    refine regionLift_single_block (A := ciscArch L) (lm := .erased)
      (rv := { entry := 0, bodyBlocks := [0], exits := [1, 2] }) (by rfl) ?_
    rintro fuel _ w F ⟨n, bad, rfl, hn⟩ hExit
    simp only [wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
      evalCmpPred, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      dite_true, (ciscArch L).emitLeak_erased, hEmpL]
    by_cases hz : n = 0#64
    · simp only [hz, beq_self_eq_true, ↓reduceIte]; exact hExit 2 [] w (by decide) (Or.inl ⟨rfl, rfl⟩)
    · have hbeq : (n == 0#64) = false := beq_false_of_ne hz
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact hExit 1 [.int .w64 n, .int .w64 bad] w (by decide) (Or.inr ⟨rfl, n, bad, rfl, hn, hz⟩)
  have hBodyStep : ∀ m : Nat,
      RegionLift (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit spec₁
        { entry := 1, bodyBlocks := [1], exits := [0, 3] }
        (fun args _ => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad] ∧ n.toNat = m ∧ n ≠ 0#64)
        (fun b args' _ => (b = 0 ∧ ∃ n' bad : BitVec 64, args' = [.int .w64 n', .int .w64 bad] ∧ n'.toNat < m) ∨
          (b = 3 ∧ args' = [])) := by
    intro m
    refine regionLift_single_block (A := ciscArch L) (lm := .erased)
      (rv := { entry := 1, bodyBlocks := [1], exits := [0, 3] }) (by rfl) ?_
    rintro fuel _ w F ⟨n, bad, rfl, hn, hnz⟩ hExit
    simp only [wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet, argAt, Val.asInt, Val.asBool,
      evalCmpPred, evalBinOp, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.getD, List.map, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      dite_true, (ciscArch L).emitLeak_erased, hEmpL]
    by_cases hbad : n = bad
    · simp only [hbad, beq_self_eq_true, ↓reduceIte]; exact hExit 3 [] w (by decide) (Or.inr ⟨rfl, rfl⟩)
    · have hbeq : (n == bad) = false := beq_false_of_ne hbad
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      refine hExit 0 [.int .w64 (n - 1#64), .int .w64 bad] w (by decide) (Or.inl ⟨rfl, n - 1#64, bad, rfl, ?_⟩)
      have hpos : 0 < n.toNat := by
        cases h0 : n.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hnz
        | succ _ => omega
      have hsub : (n - 1#64).toNat = n.toNat - 1 := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simp; omega))]; simp
      omega
  have hLoop :
      RegionLift (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit spec₁ rvLoop
        (fun args _ => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad])
        (fun b args' _ => (b = 2 ∨ b = 3) ∧ args' = []) := by
    refine regionLift_loop (A := ciscArch L) (lm := .erased)
      (inv := fun args _ => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad])
      (μ := fun args _ => match args with | .int .w64 n :: _ => n.toNat | _ => 0)
      (exitPost := fun b args' _ => (b = 2 ∨ b = 3) ∧ args' = []) ?_
    intro m
    have hSeq := regionLift_seq_link (A := ciscArch L) (lm := .erased)
      (rv₁ := { entry := 0, bodyBlocks := [0], exits := [1, 2] })
      (rv₂ := { entry := 1, bodyBlocks := [1], exits := [0, 3] })
      (rvOut := { entry := 0, bodyBlocks := [0, 1], exits := [0, 2, 3] })
      (exitPost := fun b args' _ =>
        (b = 0 ∧ (∃ n bad : BitVec 64, args' = [.int .w64 n, .int .w64 bad]) ∧
          (match args' with | .int .w64 n :: _ => n.toNat | _ => 0) < m) ∨
        (b ∈ rvLoop.exits ∧ (b = 2 ∨ b = 3) ∧ args' = []))
      rfl (by intro b hb; simp at hb ⊢; rcases hb with rfl | rfl <;> simp)
      (by intro b hb hne; simp at hb ⊢; rcases hb with rfl | rfl; exact absurd rfl hne; simp)
      (hHeaderStep m)
      (by intro _ _ hm; rcases hm with ⟨h2, _⟩ | ⟨_, h1⟩; exact absurd h2 (by decide); exact h1)
      (hBodyStep m)
      (by intro _ _ _ _ ho; rcases ho with ⟨rfl, n', bad, rfl, hlt⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, ⟨n', bad, rfl⟩, hlt⟩
          · exact Or.inr ⟨by decide, Or.inr rfl, rfl⟩)
      (by intro _ _ _ _ hne hm; rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
          · exact Or.inr ⟨by decide, Or.inl rfl, rfl⟩
          · exact absurd rfl hne)
    exact regionLift_weaken hSeq (by rintro _ _ ⟨⟨n, bad, rfl⟩, hm⟩; exact ⟨n, bad, rfl, hm⟩) (fun _ _ _ _ h => h)
  have hClosed :
      RegionLift (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit spec₁
        { entry := 0, bodyBlocks := [0, 1, 2, 3], exits := [] }
        (fun args _ => ∃ n bad : BitVec 64, args = [.int .w64 n, .int .w64 bad]) (fun _ _ _ => False) := by
    refine regionLift_seq (A := ciscArch L) (lm := .erased) (rv₁ := rvLoop)
      (rvOut := { entry := 0, bodyBlocks := [0, 1, 2, 3], exits := [] }) rfl hLoop ?_
    intro b hb
    simp only [rvLoop, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · refine regionLift_single_block (A := ciscArch L) (lm := .erased)
        (rv := { entry := 2, bodyBlocks := [0, 1, 2, 3], exits := [] }) (by rfl) ?_
      rintro _ _ w F ⟨_, rfl⟩ _
      dsimp only [twoExitLoopFn, wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet,
        List.reverse_nil, List.getD, List.map, List.getElem?_cons_zero, Option.getD_some]
      rw [(ciscArch L).emitLeak_erased, hEmpL]; exact hDone w F
    · refine regionLift_single_block (A := ciscArch L) (lm := .erased)
        (rv := { entry := 3, bodyBlocks := [0, 1, 2, 3], exits := [] }) (by rfl) ?_
      rintro _ _ w F ⟨_, rfl⟩ _
      dsimp only [twoExitLoopFn, wpOps, wpOp, wpTerm, evalCorePureOp, envGetList, envGet,
        List.reverse_nil, List.getD, List.map, List.getElem?_cons_zero, Option.getD_some]
      rw [(ciscArch L).emitLeak_erased, hEmpL]; exact hAbort w F
  exact ⟨hLoopWf, wpFn_of_regionLift (A := ciscArch L) (lm := .erased) rfl rfl
    (regionLift_frame_user spec₂ inv₂ hClosed) ⟨⟨n0, bad0, rfl⟩, hInv0⟩⟩

end ShallowStateSection

/-! ## Section 5: `FlatFallback` Allocator Bridges (`malloc`/`free`/`brk`/`mmap`) -/

theorem s5_flatMap_and_flatSlab_ops {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]
    (m : FlatMap) (s s₁ s₂ : FlatSlab) (base : BitVec 64)
    (bs1 bs2 : Bytes) (off len : Nat) (h : off + len ≤ s.len) (h1 : bs1.length ≤ 2 ^ 64)
    (hrnw : base.toNat + 8 ≤ 2 ^ 64) (hwnw : (base + 16#64).toNat + bs2.length ≤ 2 ^ 64)
    (hdisj : base.toNat + 8 ≤ (base + 16#64).toNat ∨ (base + 16#64).toNat + bs2.length ≤ base.toNat)
    (hadj : s₁.base + BitVec.ofNat 64 s₁.len = s₂.base)
    (hnwM : s₁.base.toNat + (s₁.len + s₂.len) ≤ 2 ^ 64) :
    (m.writeBytes base bs1).readBytes base bs1.length = bs1 ∧
    (m.writeBytes (base + 16#64) bs2).readBytes base 8 = m.readBytes base 8 ∧
    s.interp (L := L) =
      L.sepConj ((s.splitAt off (by omega)).1.interp (L := L)) ((s.splitAt off (by omega)).2.interp (L := L)) ∧
    L.sepConj (s₁.interp (L := L)) (s₂.interp (L := L)) = (s₁.merge s₂ hadj hnwM).interp (L := L) ∧
    s.interp (L := L) =
      L.sepConj ((s.carve off len h).1.interp (L := L))
        (L.sepConj ((s.carve off len h).2.1.interp (L := L)) ((s.carve off len h).2.2.interp (L := L))) :=
  ⟨FlatMap.readBytes_writeBytes_eq m base bs1 h1,
   FlatMap.readBytes_writeBytes_disjoint m base (base + 16#64) 8 bs2 hrnw hwnw hdisj,
   FlatSlab.interp_splitAt_eq s off (by omega),
   FlatSlab.interp_merge_eq s₁ s₂ hadj hnwM,
   FlatSlab.interp_carve_eq s off len h⟩

section PolyFlatFallback

variable {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]

/-- Full `malloc` (`interp_malloc_carve`) → `Origins` write → `free` (`interp_free_absorb`)
    round-trip polymorphic over any `IpmLogic Prop_`. -/
theorem s5_malloc_write_free_roundtrip (st : MemState) (s : FlatSlab)
    (off n : Nat) (h : off + n ≤ s.len) (hws : st.WellSized)
    (newBs : Bytes) (hNewLen : newBs.length = n)
    (hMut :
      let c := s.carve off n h
      L.Entails (L.ptsTo (s.base + BitVec.ofNat 64 off) .full c.2.1.toBytes)
        (L.ptsTo (s.base + BitVec.ofNat 64 off) .full newBs)) :
    let c := s.carve off n h
    let o : Origin := ⟨.mut, ⟨s.base + BitVec.ofNat 64 off, n⟩⟩
    let allocRes := st.alloc o c.2.1.toBytes
    let stWritten := allocRes.1.writeOrigin allocRes.2 newBs
    let hnw : c.1.base.toNat + (c.1.len + newBs.length + c.2.2.len) ≤ 2 ^ 64 := by
      have := s.noWrap; dsimp only [c, FlatSlab.carve]; omega
    let hsuf : c.1.base + BitVec.ofNat 64 (c.1.len + newBs.length) = c.2.2.base := by
      dsimp only [c, FlatSlab.carve]; rw [hNewLen]
    let merged := c.1.absorb newBs c.2.2 hsuf hnw
    L.Entails (L.sepConj (interp (L := L) st) (s.interp (L := L)))
      (L.sepConj (interp (L := L) (stWritten.free allocRes.2)) (merged.interp (L := L))) := by
  intro c o allocRes stWritten hnw hsuf merged
  have hCarve := interp_malloc_carve (L := L) st s off n h
  have ho : allocRes.1.origins[allocRes.2]? = some (some o) := by simp [allocRes, MemState.alloc]
  have hWsAlloc : allocRes.1.WellSized := wellSized_malloc_carve hws s off n h
  have hWsWritten : stWritten.WellSized := by
    intro i oi hoi
    dsimp only [stWritten, MemState.writeOrigin] at hoi ⊢
    by_cases hi : i == allocRes.2
    · have heq : i = allocRes.2 := beq_iff_eq.mp hi; subst heq
      rw [ho] at hoi; cases hoi; simp [hNewLen, o]
    · simp only [hi, Bool.false_eq_true, ↓reduceIte]; exact hWsAlloc i oi hoi
  have hoW : stWritten.origins[allocRes.2]? = some (some o) := ho
  have hnwNew : (s.base + BitVec.ofNat 64 off).toNat + newBs.length ≤ 2 ^ 64 := by
    have := c.2.1.noWrap; dsimp only [c, FlatSlab.carve] at this; omega
  have hStepWrite : L.Entails (interp (L := L) allocRes.1) (interp (L := L) stWritten) := by
    have h1 := interp_munmap_origin_eq (L := L) ho
    have h2 := interp_flat_to_origin_eq (L := L) ho rfl
      (FlatSlab.ofBytes (s.base + BitVec.ofNat 64 off) newBs hnwNew) rfl
    have hBytes0 : allocRes.1.bytes allocRes.2 = c.2.1.toBytes := by simp [allocRes, MemState.alloc]
    have hOfB : (FlatSlab.ofBytes (s.base + BitVec.ofNat 64 off) newBs hnwNew).toBytes = newBs :=
      FlatSlab.ofBytes_toBytes _ _ _
    rw [hOfB] at h2; rw [h1, hBytes0, ← h2]; dsimp only [FlatSlab.interp]; rw [hOfB]
    exact L.sepConj_mono (L.entails_refl _) hMut
  have hFree := interp_free_absorb (L := L) hoW rfl hWsWritten c.1 c.2.2 rfl
    (by dsimp only [c, FlatSlab.carve, o])
    (by have := s.noWrap; dsimp only [c, FlatSlab.carve, o]; omega)
  have hBytes1 : stWritten.bytes allocRes.2 = newBs := by simp [stWritten, MemState.writeOrigin]
  have hFreeEq :
      c.1.absorb (stWritten.bytes allocRes.2) c.2.2
        (by rw [hWsWritten allocRes.2 o hoW]; dsimp only [c, FlatSlab.carve, o])
        (by have := s.noWrap; rw [hWsWritten allocRes.2 o hoW]; dsimp only [c, FlatSlab.carve, o]; omega) =
      merged := by simp only [merged, FlatSlab.absorb, hBytes1]
  rw [hFreeEq] at hFree
  exact L.entails_trans hCarve (L.entails_trans (L.sepConj_mono hStepWrite (L.entails_refl _)) hFree)

theorem s5_brk_mmap_munmap_and_scoped_fallback
    (st : MemState) (s : FlatSlab) (extraBs mapBs : Bytes) (addr : BitVec 64)
    (oid : OriginId) (o : Origin) (s' : FlatSlab)
    (hBrkNw : s.base.toNat + (s.len + extraBs.length) ≤ 2 ^ 64)
    (hMapNw : addr.toNat + mapBs.length ≤ 2 ^ 64)
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hws : st.WellSized) (hnwO : o.ext.base.toNat + (st.bytes oid).length ≤ 2 ^ 64)
    (hBase : s'.base = o.ext.base) (hLen : s'.len = o.ext.len)
    (hUpdate : L.Entails ((FlatSlab.ofBytes o.ext.base (st.bytes oid) hnwO).interp (L := L))
      (s'.interp (L := L))) :
    L.Entails (L.sepConj (s.interp (L := L)) (L.ptsTo (s.base + BitVec.ofNat 64 s.len) .full extraBs))
      ((s.extend extraBs hBrkNw).interp (L := L)) ∧
    L.Entails (L.sepConj (interp (L := L) st) (L.ptsTo addr .full mapBs))
      (interp (L := L) (st.alloc ⟨.mut, ⟨addr, mapBs.length⟩⟩ mapBs).1) ∧
    L.Entails (interp (L := L) st)
      (L.sepConj (interp (L := L) (st.free oid)) (L.ptsTo o.ext.base o.kind.dq (st.bytes oid))) ∧
    L.Entails (L.ptsTo addr .full mapBs) ((FlatSlab.ofBytes addr mapBs hMapNw).interp (L := L)) ∧
    L.Entails (s.interp (L := L)) (L.ptsTo s.base .full s.toBytes) ∧
    L.Entails (L.sepConj (interp (L := L) (st.free oid)) (s'.interp (L := L)))
      (interp (L := L) (st.writeOrigin oid s'.toBytes)) ∧
    L.Entails (interp (L := L) st) (interp (L := L) (st.writeOrigin oid s'.toBytes)) ∧
    (st.writeOrigin oid s'.toBytes).WellSized :=
  ⟨interp_brk_extend s extraBs hBrkNw,
   interp_mmap_origin st .mut addr mapBs,
   interp_munmap_origin ho,
   interp_mmap_slab addr mapBs hMapNw,
   interp_munmap_slab s,
   interp_flat_to_origin ho hmut s' hBase,
   L.entails_trans (interp_origin_to_flat ho hmut hnwO)
     (L.entails_trans (L.sepConj_mono hUpdate (L.entails_refl _))
       (interp_flat_to_origin_wand s' hBase hLen)),
   wellSized_flat_to_origin hws ho s' hLen⟩

end PolyFlatFallback

/-! ## Section 6: `CtCallSite` & `v4_ct_call` (Constant-Time Composition & Public-Address Discharge) -/

def ctStepA : CtCallSummary (BitVec 64) (List (BitVec 8)) CiscDivW :=
  CtCallSummary.ofCleanEffect (fun base => .memRead base 8) (fun _ => ⟨_, rfl⟩)

def ctStepB : CtCallSummary (BitVec 64) (List (BitVec 8)) CiscDivW :=
  CtCallSummary.ofCleanEffect (fun base => .memWrite (base + 8#64) 8) (fun _ => ⟨_, rfl⟩)

theorem s6_ct_combinators_sound_and_noninterference (pub : BitVec 64)
    (sec₁ sec₂ : List (BitVec 8)) (c : BitVec 64 → Bool) (iters : BitVec 64 → Nat)
    (tr₁ tr₂ : List (AsmCore.Effect CiscDivW))
    (h₁ : (((ctStepA.seq ctStepB).summary pub sec₁)).ctDelta = some tr₁)
    (h₂ : (((ctStepA.seq ctStepB).summary pub sec₂)).ctDelta = some tr₂) :
    (∀ p : BitVec 64, ∃ δ : List (AsmCore.Effect CiscDivW), AsmCore.ctTraceEquiv δ δ ∧
      ∀ s : List (BitVec 8), ((CtCallSummary.empty CiscDivW (Pub := BitVec 64) (Sec := List (BitVec 8))).summary p s).ctDelta = some δ) ∧
    (∀ p : BitVec 64, ∃ δ : List (AsmCore.Effect CiscDivW), AsmCore.ctTraceEquiv δ δ ∧
      ∀ s : List (BitVec 8), ((CtCallSummary.seqList [ctStepA, ctStepB]).summary p s).ctDelta = some δ) ∧
    (∀ p : BitVec 64, ∃ δ : List (AsmCore.Effect CiscDivW), AsmCore.ctTraceEquiv δ δ ∧
      ∀ s : List (BitVec 8), ((CtCallSummary.cond c ctStepA ctStepB).summary p s).ctDelta = some δ) ∧
    (∀ p : BitVec 64, ∃ δ : List (AsmCore.Effect CiscDivW), AsmCore.ctTraceEquiv δ δ ∧
      ∀ s : List (BitVec 8), ((CtCallSummary.loop iters (fun _ => ctStepA)).summary p s).ctDelta = some δ) ∧
    (∀ p : Nat, ∃ δ : List (AsmCore.Effect CiscDivW), AsmCore.ctTraceEquiv δ δ ∧
      ∀ s : BitVec 8, ((ctStepA.reparam (BitVec.ofNat 64) (fun b => [b])).summary p s).ctDelta = some δ) ∧
    AsmCore.ctTraceEquiv tr₁ tr₂ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> v4_ct_call

theorem s6_ct_seq_trace_compose_and_callStep
    (pub₁ pub₂ : BitVec 64) (sec₁a sec₁b sec₂a sec₂b : List (BitVec 8))
    (tr₁a tr₁b tr₂a tr₂b pref₁ pref₂ : List (AsmCore.Effect CiscDivW))
    (st₁ st₂ : MemState)
    (hlay : PublicLayout st₁.origins st₂.origins) (hlen : st₁.origins.length = st₂.origins.length)
    (hpref : AsmCore.ctTraceEquiv pref₁ pref₂)
    (h₁a : (ctStepA.summary pub₁ sec₁a).ctDelta = some tr₁a)
    (h₁b : (ctStepB.summary pub₂ sec₂a).ctDelta = some tr₁b)
    (h₂a : (ctStepA.summary pub₁ sec₁b).ctDelta = some tr₂a)
    (h₂b : (ctStepB.summary pub₂ sec₂b).ctDelta = some tr₂b) :
    AsmCore.ctTraceEquiv (tr₁a ++ tr₁b) (tr₂a ++ tr₂b) ∧
    CtCallStep (st₁.applyCall [] [] [] [] []) (st₂.applyCall [] [] [] [] []) pref₁ pref₂ tr₁a tr₂a := by
  refine ⟨by v4_ct_call [ctStepA, ctStepB],
    ct_call_site_step ctStepA pub₁ sec₁a sec₁b hlay hlen []
      (by v4_call_with) (by v4_call_with) [] [] [] [] rfl hpref h₁a h₂a⟩

theorem s6_publicLayout_preserved_stacked_calls
    (st₁ st₂ : MemState) (o₁ o₂ : Origin) (b₁ b₂ f₁ f₂ : Bytes)
    (hlay : PublicLayout st₁.origins st₂.origins)
    (hlen : st₁.origins.length = st₂.origins.length) (hext : o₁.ext = o₂.ext) :
    let st₁' := (((st₁.writeOrigin 0 b₁).alloc o₁ f₁).1.free 0).applyCall
      [false, true] [⟨0, 0, 8⟩, ⟨1, 0, 8⟩] [[], b₁] [] []
    let st₂' := (((st₂.writeOrigin 0 b₂).alloc o₂ f₂).1.free 0).applyCall
      [false, true] [⟨0, 0, 8⟩, ⟨1, 0, 8⟩] [[], b₂] [] []
    PublicLayout st₁'.origins st₂'.origins := by
  intro st₁' st₂'; dsimp only [st₁', st₂']
  v4_ct_call
  simp [MemState.free, MemState.alloc, MemState.writeOrigin, hlen]

theorem s6_public_addr_leakEvent_and_ciscArch_emitLeak {Prop_ : Type}
    (L : AtomSep.IPM.IpmLogic Prop_) (lm : LeakModel)
    (os₁ os₂ : Origins) (addr₁ addr₂ : BitVec 64) (s : Slice)
    (hlay : PublicLayout os₁ os₂)
    (h₁ : Resolves os₁ addr₁ MemW.w64.bytes s) (h₂ : Resolves os₂ addr₂ MemW.w64.bytes s) :
    addr₁ = addr₂ ∧
    LeakEvent.memRead addr₁ .w64 = LeakEvent.memRead addr₂ .w64 ∧
    LeakEvent.memWrite addr₁ .w64 = LeakEvent.memWrite addr₂ .w64 ∧
    AsmCore.ctEffectEquiv (DivW := CiscDivW) (.memRead addr₁ 8) (.memRead addr₂ 8) ∧
    (ciscArch L).emitLeak lm (.memRead addr₁ .w64) = (ciscArch L).emitLeak lm (.memRead addr₂ .w64) ∧
    (ciscArch L).emitLeak lm (.memWrite addr₁ .w64) = (ciscArch L).emitLeak lm (.memWrite addr₂ .w64) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> v4_ct_call

/-- Fail-closed theorem: `.varTime` effects are rejected by `AsmCore.ctTraceEquiv`. -/
theorem s6_varTime_rejected :
    ¬ AsmCore.ctTraceEquiv (DivW := CiscDivW) [.varTime] [.varTime] := by
  intro ⟨t, ht₁, _⟩
  simp [AsmCore.ctTrace?, AsmCore.ctEffect?] at ht₁

-- Negative `#guard_msgs` check: `v4_ct_call` fails closed on a `.varTime` trace.
/--
error: v4_ct_call: could not discharge `AsmCore.ctTraceEquiv` goal:
AsmCore.ctTraceEquiv [AsmCore.Effect.varTime] [AsmCore.Effect.varTime]
-/
#guard_msgs in
example : AsmCore.ctTraceEquiv (DivW := CiscDivW) [.varTime] [.varTime] := by
  v4_ct_call

/-! ## Section 7: `WorldCallSummary`, `UninitRegion`, `regionLiftTerm_then*`, & `FlatSlab` Ergonomics -/

section ShallowErgonomicsTests

variable {Prop_ : Type} [L : AtomSep.IPM.IpmLogic Prop_]

/-- Example `WorldCallSummary` updating both a mutable slice and a `Nat` counter user state. -/
def bumpMutSummary : Shallow.WorldCallSummary Nat CiscDivW where
  params := [true]
  pre := fun _ _ _ _ => True
  post := fun _ _ _ u _ _ fresh u' => fresh = [] ∧ u' = u + 1

/-- Example `WorldCallSummary` updating a mutable slice with a read-only borrow and user state. -/
def bumpWriteRoSummary : Shallow.WorldCallSummary Nat CiscDivW where
  params := [true, false]
  pre := fun _ _ _ _ => True
  post := fun _ _ _ u _ _ fresh u' => fresh = [] ∧ u' = u + 1

/-- `WorldCallSummary.ofCallSummary`, `instOk`, `frameUser`, and polymorphic framing/application
    for both `[true]` and `[true, false]` shapes. -/
theorem s7_worldCallSummary_ergonomics (spec : ShallowState Nat Prop_)
    (w : WorldState Nat) (sMut sRo : Slice) (oRo : Origin)
    (addrMut addrRo : BitVec 64) (nMut nRo : Nat) (newBs : Bytes) (u' : Nat)
    (hMemInst : InstOk w.mem memcpySummary [sMut, sRo])
    (hMut1 : bumpMutSummary.instOk w [sMut])
    (hWriteRo : bumpWriteRoSummary.instOk w [sMut, sRo])
    (hresMut : Resolves w.mem.origins addrMut nMut sMut)
    (hoRo : w.mem.origins[sRo.origin]? = some (some oRo))
    (hresRo : Resolves w.mem.origins addrRo nRo sRo)
    (hws : w.mem.WellSized) (hlen : newBs.length = nMut)
    (hCall1 : L.Entails
      (L.sepConj (L.ptsTo addrMut .full (w.mem.readSlice sMut)) (spec.interpState w.user))
      (L.sepConj (L.ptsTo addrMut .full newBs) (spec.interpState u')))
    (hCall2 : L.Entails
      (L.sepConj (L.ptsTo addrMut .full (w.mem.readSlice sMut))
        (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
          (spec.interpState w.user)))
      (L.sepConj (L.ptsTo addrMut .full newBs)
        (L.sepConj (L.ptsTo addrRo oRo.kind.dq (w.mem.readSlice sRo))
          (spec.interpState u')))) :
    (Shallow.WorldCallSummary.ofCallSummary (U := Nat) memcpySummary).instOk w [sMut, sRo] ∧
    (bumpMutSummary.frameUser (U₂ := Bool)).instOk ⟨w.mem, (w.user, true)⟩ [sMut] ∧
    L.Entails (interpWorld (L := L) spec w)
      (interpWorld (L := L) spec
        ⟨w.mem.applyCall bumpMutSummary.params [sMut] [newBs] bumpMutSummary.consumed [], u'⟩) ∧
    L.Entails (interpWorld (L := L) spec w)
      (interpWorld (L := L) spec
        ⟨w.mem.applyCall bumpWriteRoSummary.params [sMut, sRo] [newBs, []]
          bumpWriteRoSummary.consumed [], u'⟩) :=
  ⟨(Shallow.WorldCallSummary.ofCallSummary_instOk_iff memcpySummary w [sMut, sRo]).mpr hMemInst,
   hMut1,
   interpWorld_worldCall_mut1_apply_of_instOk spec rfl rfl hMut1 hresMut hws hlen hCall1,
   interpWorld_worldCall_write_apply_of_instOk spec rfl rfl hWriteRo hresMut hoRo hresRo hws hlen hCall2⟩

/-- `UninitRegion` / `uninitRegionState` empty, split, merge, `ElimUninit` materialization, and
    `ElimBupd` reclamation (both standalone and framed with a sibling user state `U`). -/
theorem s7_uninitRegion_lifecycle {U : Type} (specU : ShallowState U Prop_)
    {Q : Prop_} [AtomSep.IPM.ElimUninit (L := L) Q] [AtomSep.IPM.ElimBupd (L := L) Q]
    (m : MemState) (u : UninitRegion) (x : U) (F : Prop_) (k : Nat) (hle : k ≤ u.len)
    (hContAll : ∀ bs : Bytes, bs.length = u.len →
      L.Entails (L.sepConj (interp (L := L) (m.alloc ⟨.mut, ⟨u.base, u.len⟩⟩ bs).1) F) Q)
    (hContPrefix : ∀ bs : Bytes, bs.length = k →
      L.Entails
        (L.sepConj
          (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L)))
            ⟨(m.alloc ⟨.mut, ⟨u.base, k⟩⟩ bs).1, (x, u.advance k)⟩)
          F)
        Q)
    (oid : OriginId) (o : Origin) (ho : m.origins[oid]? = some (some o))
    (hmut : o.kind = .mut) (hws : m.WellSized)
    (hadj : u.base = o.ext.base + BitVec.ofNat 64 o.ext.len)
    (hContReclaim : L.Entails
      (L.sepConj
        (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L)))
          ⟨m.free oid, (x, ⟨o.ext.base, o.ext.len + u.len⟩)⟩)
        F)
      Q) :
    interpWorld (L := L) (uninitRegionState (L := L)) ⟨m, UninitRegion.empty u.base⟩ =
      interp (L := L) m ∧
    L.Entails ((uninitRegionState (L := L)).interpState u)
      (L.sepConj (L.ptsToUninit u.base k)
        ((uninitRegionState (L := L)).interpState (u.advance k))) ∧
    L.Entails
      (L.sepConj (L.ptsToUninit u.base k)
        ((uninitRegionState (L := L)).interpState ⟨u.base + BitVec.ofNat 64 k, u.len - k⟩))
      ((uninitRegionState (L := L)).interpState ⟨u.base, k + (u.len - k)⟩) ∧
    L.Entails (L.sepConj (interpWorld (L := L) (uninitRegionState (L := L)) ⟨m, u⟩) F) Q ∧
    L.Entails
      (L.sepConj
        (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L))) ⟨m, (x, u)⟩)
        F)
      Q ∧
    L.Entails
      (L.sepConj
        (interpWorld (L := L) (ShallowState.prod specU (uninitRegionState (L := L))) ⟨m, (x, u)⟩)
        F)
      Q :=
  ⟨interpWorld_uninitRegion_empty_eq m u.base,
   uninitRegion_split u hle,
   uninitRegion_merge u.base k (u.len - k),
   interpWorld_uninitRegion_materialize ⟨m, u⟩ F hContAll,
   interpWorld_prod_uninitRegion_materialize_prefix specU ⟨m, (x, u)⟩ F hle hContPrefix,
   interpWorld_prod_uninitRegion_reclaim_prepend_elim specU (w := ⟨m, (x, u)⟩) F
     ho hmut hws hadj hContReclaim⟩

/-- `regionLiftTerm_then` and `regionLiftTerm_then_link` unify `?rv₁` and `?rv₂` from `hFirst` /
    `hSecond` without explicit `rv₁ :=` / `rv₂ :=` arguments or manual `rfl` for `hEntry`. -/
theorem s7_regionLiftTerm_then_and_then_link_unify
    (envCtx : (ciscArch L).EnvCtx) (cfg : (ciscArch L).CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect (ciscArch L).DivW) → Prop)
    (hHeader : RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
      (ShallowState.unit (L := L)) { entry := 0, bodyBlocks := [0], exits := [1, 2] }
      (fun _ _ => True) (fun b _ _ => b = 1 ∨ b = 2))
    (hBody : RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
      (ShallowState.unit (L := L)) { entry := 1, bodyBlocks := [1], exits := [0, 3] }
      (fun _ _ => True) (fun b _ _ => b = 0 ∨ b = 3))
    (hDone : RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
      (ShallowState.unit (L := L)) { entry := 2, bodyBlocks := [2], exits := [] }
      (fun _ _ => True) (fun _ _ _ => False))
    (hAbort : RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
      (ShallowState.unit (L := L)) { entry := 3, bodyBlocks := [3], exits := [] }
      (fun _ _ => True) (fun _ _ _ => False)) :
    RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
      (ShallowState.unit (L := L)) { entry := 0, bodyBlocks := [0, 1], exits := [0, 2, 3] }
      (fun _ _ => True) (fun b _ _ => b = 0 ∨ b = 2 ∨ b = 3) ∧
    RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
      (ShallowState.unit (L := L)) { entry := 0, bodyBlocks := [0, 1, 2, 3], exits := [0] }
      (fun _ _ => True) (fun b _ _ => b = 0) := by
  -- No explicit `rv₁ :=`, `rv₂ :=`, or `hEntry := rfl` needed on `regionLiftTerm_then_link`!
  have hLinked :
      RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
        (ShallowState.unit (L := L)) { entry := 0, bodyBlocks := [0, 1], exits := [0, 2, 3] }
        (fun _ _ => True) (fun b _ _ => b = 0 ∨ b = 2 ∨ b = 3) := by
    refine regionLiftTerm_then_link hHeader hBody
      (fun _ _ _ => trivial)
      (fun b _ _ _ h => by rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inr rfl))
      (fun b _ _ _ hne h => by rcases h with rfl | rfl; exact absurd rfl hne; exact Or.inr (Or.inl rfl))
      (fun b hb => by simp at hb ⊢; rcases hb with rfl | rfl <;> simp)
      (fun b hb hne => by simp at hb ⊢; rcases hb with rfl | rfl; exact absurd rfl hne; simp)
  -- No explicit `rv₁ :=` or `hEntry := rfl` needed on `regionLiftTerm_then`!
  have hComposed :
      RegionLiftTerm (ciscArch L) .erased envCtx cfg twoExitLoopFn ab post tailPost onExit
        (ShallowState.unit (L := L)) { entry := 0, bodyBlocks := [0, 1, 2, 3], exits := [0] }
        (fun _ _ => True) (fun b _ _ => b = 0) := by
    refine regionLiftTerm_then hLinked ?_
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact regionLiftTerm_weaken
        (regionLiftTerm_exit (ShallowState.unit (L := L)) 0 (fun _ _ => True))
        (fun _ _ _ => trivial) (fun _ _ _ _ h => h.1)
    · exact regionLiftTerm_weaken
        (regionLiftTerm_widen_exits (rv := { entry := 2, bodyBlocks := [2], exits := [] })
          rfl (fun _ hm => by cases hm) hDone)
        (fun _ _ _ => trivial) (fun _ _ _ _ h => False.elim h)
    · exact regionLiftTerm_weaken
        (regionLiftTerm_widen_exits (rv := { entry := 3, bodyBlocks := [3], exits := [] })
          rfl (fun _ hm => by cases hm) hAbort)
        (fun _ _ _ => trivial) (fun _ _ _ _ h => False.elim h)
  exact ⟨hLinked, hComposed⟩

/-- `flatSlabShallowState`, `FlatSlab.readRange`, `FlatSlab.writeRange_*`, and `FlatSlab.focus_*`. -/
theorem s7_flatSlab_shallowState_and_focus (m : MemState) (s : FlatSlab)
    (off n : Nat) (bs' : Bytes) (hbound : off + n ≤ s.len) (hlen : bs'.length = n)
    (hstep : L.Entails (L.ptsTo (s.base + BitVec.ofNat 64 off) .full (s.readRange off n))
      (L.ptsTo (s.base + BitVec.ofNat 64 off) .full bs')) :
    interpWorld (L := L) (flatSlabShallowState (L := L)) ⟨m, s⟩ =
      L.sepConj (interp (L := L) m) (s.interp (L := L)) ∧
    (s.writeRange off bs').base = s.base ∧
    (s.writeRange off bs').len = s.len ∧
    (s.writeRange off bs').readRange off bs'.length = bs' ∧
    L.Entails (s.interp (L := L)) (s.interp (L := L)) ∧
    L.Entails (s.interp (L := L)) ((s.writeRange off bs').interp (L := L)) :=
  ⟨interpWorld_flatSlab_eq m s,
   FlatSlab.writeRange_base s off bs',
   FlatSlab.writeRange_len s off bs',
   FlatSlab.readRange_writeRange_eq s off bs' (by omega),
   L.entails_trans (FlatSlab.focus_read s off n hbound) (AtomSep.IPM.IpmLogic.sepImp_mp_symm _ _),
   FlatSlab.focus_range_apply s off n bs' hbound hlen hstep⟩

end ShallowErgonomicsTests

end ProofLib.Core.Testing.V4.ShallowTacticTests
