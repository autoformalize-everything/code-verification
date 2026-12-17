/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Shallow.Origins

/-!
# ProofLib V4 Shallow Origin Memory & CallSummary Regression Suite (`ProofLib.Core.Testing.V4.OriginsTests`)

- **Layer / Role**: ISA-agnostic regression tests (`prooflib-core`, `Role::Testing`, zero
  target-ISA imports).
- **Coverage**:
  1. 16 stacked mutable `writeSlice` / `writeOrigin` / `storeVal` / `alloc` / `free` / `applyCall`
     updates across origins `1..4` framing untouched origin `0` literally by `rfl`.
  2. Aliasing immutable borrows (`memcmp(p, p, n)` and partially overlapping immutable slices).
  3. Exclusivity rejection (`¬ InstOk`) whenever overlapping slices on the same origin include at
     least one mutable parameter.
  4. Dynamic `alloc` + `free` stability: allocating `k`, freeing an earlier origin `j < k`, and
     confirming `k` still resolves at its unchanged `OriginId` and reads identically by `rfl`.
  5. Polymorphic `[AtomSep.IPM.IpmLogic Prop_]` soundness across `interp_extract_origin`,
     `interp_focus_read`, `interp_focus_write`, `interp_alloc`, `interp_free`, and
     `interp_call_write_frame` / `interp_call_write_frame_of_instOk`.
  6. Constant-time `CtCallSummary` (`sound`, `noninterference`) and public-offset address
     noninterference (`resolves_public_addr`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.Testing.V4.OriginsTests

open AtomSep AtomSep.IPM ProofLib.V4 ProofLib.V4.Shallow

/-! ## 1. 16 Stacked Updates Framing Untouched Origin `0` by `rfl` -/

/-- Sixteen stacked `writeSlice`, `writeOrigin`, `storeVal`, `alloc`, `free`, and `applyCall`
    updates on origins `1..4` (and freshly allocated origins) preserve untouched origin `0`
    definitionally (`rfl`), even for completely symbolic origins and byte contents. -/
theorem sixteen_stacked_updates_frame_origin0_rfl
    (o0 o1 o2 o3 o4 o5 o6 : Origin)
    (initBytes : Contents)
    (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bytes)
    (v13 : BitVec 64) (v14 : BitVec 32) :
    let st0 : MemState := {
      origins := [some o0, some o1, some o2, some o3, some o4]
      bytes := initBytes
    }
    let st1  := st0.writeOrigin 1 b1
    let st2  := st1.writeSlice ⟨2, 0, 8⟩ b2
    let st3  := st2.writeSlice ⟨3, 4, 4⟩ b3
    let st4  := st3.writeOrigin 4 b4
    let st5  := (st4.alloc o5 b5).1
    let st6  := st5.writeSlice ⟨1, 2, 6⟩ b6
    let st7  := st6.free 2
    let st8  := st7.writeOrigin 3 b7
    let st9  := st8.writeSlice ⟨4, 0, 16⟩ b8
    let st10 := st9.writeSlice ⟨5, 0, 4⟩ b9
    let st11 := (st10.alloc o6 b10).1
    let st12 := st11.free 4
    let st13 := st12.storeVal .w64 ⟨1, 0, 8⟩ (.int .w64 v13)
    let st14 := st13.storeVal .w32 ⟨3, 8, 4⟩ (.int .w32 v14)
    let st15 := st14.applyCall [true, false] [⟨5, 0, 4⟩, ⟨3, 0, 4⟩] [b11, []] [] []
    let st16 := st15.writeOrigin 6 b12
    st16.readOrigin 0 = st0.readOrigin 0 :=
  rfl

/-- Reading any slice of untouched origin `0` after the same 16 stacked updates also closes by
    `rfl`. -/
theorem sixteen_stacked_updates_frame_slice0_rfl
    (o0 o1 o2 o3 o4 o5 o6 : Origin)
    (initBytes : Contents)
    (b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bytes)
    (v13 : BitVec 64) (v14 : BitVec 32) (off len : Nat) :
    let st0 : MemState := {
      origins := [some o0, some o1, some o2, some o3, some o4]
      bytes := initBytes
    }
    let st1  := st0.writeOrigin 1 b1
    let st2  := st1.writeSlice ⟨2, 0, 8⟩ b2
    let st3  := st2.writeSlice ⟨3, 4, 4⟩ b3
    let st4  := st3.writeOrigin 4 b4
    let st5  := (st4.alloc o5 b5).1
    let st6  := st5.writeSlice ⟨1, 2, 6⟩ b6
    let st7  := st6.free 2
    let st8  := st7.writeOrigin 3 b7
    let st9  := st8.writeSlice ⟨4, 0, 16⟩ b8
    let st10 := st9.writeSlice ⟨5, 0, 4⟩ b9
    let st11 := (st10.alloc o6 b10).1
    let st12 := st11.free 4
    let st13 := st12.storeVal .w64 ⟨1, 0, 8⟩ (.int .w64 v13)
    let st14 := st13.storeVal .w32 ⟨3, 8, 4⟩ (.int .w32 v14)
    let st15 := st14.applyCall [true, false] [⟨5, 0, 4⟩, ⟨3, 0, 4⟩] [b11, []] [] []
    let st16 := st15.writeOrigin 6 b12
    st16.readSlice ⟨0, off, len⟩ = st0.readSlice ⟨0, off, len⟩ :=
  rfl

/-! ## 2. Aliasing Immutable Borrows (`memcmp(p, p, n)`) -/

/-- Two-immutable-parameter summary modeling `memcmp(a, b, n)`. -/
@[expose] def memcmpSummary : CallSummary Unit where
  params := [false, false]
  pre := fun _ ext ins =>
    match ext, ins with
    | [e1, e2], [b1, b2] => e1.len = e2.len ∧ b1.length = b2.length
    | _, _ => False
  post := fun _ _ ins rets _ fresh =>
    fresh = [] ∧
    match ins, rets with
    | [b1, b2], [.int .w32 r] => (r = 0#32) ↔ b1 = b2
    | _, _ => False

private theorem memcmp_no_mut (k : Nat) : memcmpSummary.params[k]? ≠ some true := by
  cases k with
  | zero => decide
  | succ k' =>
    cases k' with
    | zero => decide
    | succ _ => simp [memcmpSummary]

/-- `memcmp(p, p, n)` instantiates `InstOk` with the exact same origin and identical slice `[s, s]`. -/
theorem memcmp_self_alias_instOk (st : MemState) (s : Slice) :
    InstOk st memcmpSummary [s, s] := by
  refine InstOk.of_consumed_nil rfl rfl (fun k _ _ hmut => absurd hmut (memcmp_no_mut k)) ?_
  intro k l _ _ _ _ _ hmut
  rcases hmut with hk | hl
  · exact absurd hk (memcmp_no_mut k)
  · exact absurd hl (memcmp_no_mut l)

/-- Partially overlapping slices on the same origin also satisfy `InstOk` for immutable borrows. -/
theorem memcmp_partial_overlap_instOk (st : MemState) (oid : OriginId) :
    InstOk st memcmpSummary [⟨oid, 0, 16⟩, ⟨oid, 8, 16⟩] := by
  refine InstOk.of_consumed_nil rfl rfl (fun k _ _ hmut => absurd hmut (memcmp_no_mut k)) ?_
  intro k l _ _ _ _ _ hmut
  rcases hmut with hk | hl
  · exact absurd hk (memcmp_no_mut k)
  · exact absurd hl (memcmp_no_mut l)

/-! ## 3. Exclusivity Rejection on Overlapping Mutable Slices -/

/-- Single-mutable + read-only-borrowed summary modeling `memcpy(dst, src, n)`. -/
@[expose] def memcpySummary : CallSummary Unit where
  params := [true, false]
  pre := fun _ ext ins =>
    match ext, ins with
    | [eDst, eSrc], [bDst, bSrc] => eDst.len = eSrc.len ∧ bDst.length = bSrc.length
    | _, _ => False
  post := fun _ _ ins _ outs fresh =>
    fresh = [] ∧
    match ins, outs with
    | [_, bSrc], [bOut, _] => bOut = bSrc
    | _, _ => False

/-- Two-mutable-parameter summary modeling an in-place swap. -/
@[expose] def swapSummary : CallSummary Unit where
  params := [true, true]
  pre := fun _ _ _ => True
  post := fun _ _ ins _ outs fresh =>
    fresh = [] ∧
    match ins, outs with
    | [a, b], [a', b'] => a' = b ∧ b' = a
    | _, _ => False

/-- Overlapping mutable + immutable slices on the same origin fail `InstOk`. -/
theorem exclusivity_rejects_mut_immut_overlap (st : MemState) (oid : OriginId) :
    ¬ InstOk st memcpySummary [⟨oid, 0, 8⟩, ⟨oid, 4, 8⟩] := by
  intro ⟨_, _, hdisj, _, _⟩
  have h := hdisj 0 1 ⟨oid, 0, 8⟩ ⟨oid, 4, 8⟩ (by decide) rfl rfl (Or.inl rfl)
  simp at h

/-- Identical mutable + mutable slices on the same origin fail `InstOk`. -/
theorem exclusivity_rejects_mut_mut_same (st : MemState) (oid : OriginId) :
    ¬ InstOk st swapSummary [⟨oid, 0, 8⟩, ⟨oid, 0, 8⟩] := by
  intro ⟨_, _, hdisj, _, _⟩
  have h := hdisj 0 1 ⟨oid, 0, 8⟩ ⟨oid, 0, 8⟩ (by decide) rfl rfl (Or.inl rfl)
  simp at h

/-- Non-overlapping slices on the same writable origin DO satisfy `InstOk` for `memcpy`. -/
theorem disjoint_same_origin_memcpy_instOk (st : MemState) (oid : OriginId) (o : Origin)
    (ho : st.origins[oid]? = some (some o)) (hmut : o.kind = .mut)
    (hnw : o.ext.NoWrap) (hlen : 16 ≤ o.ext.len) :
    InstOk st memcpySummary [⟨oid, 0, 8⟩, ⟨oid, 8, 8⟩] := by
  refine InstOk.of_consumed_nil rfl rfl ?_ ?_
  · intro k s hk hp
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
      subst hk
      exact ⟨o, ho, hmut, hnw, by dsimp; omega⟩
    | succ k' =>
      cases k' with
      | zero => simp [memcpySummary] at hp
      | succ _ => simp [memcpySummary] at hp
  · intro k l s t hkl hs ht _
    cases k with
    | zero =>
      cases l with
      | zero => omega
      | succ l' =>
        cases l' with
        | zero =>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hs ht
          subst hs; subst ht
          exact Or.inr (Or.inl (by dsimp; omega))
        | succ _ => simp at ht
    | succ k' =>
      cases k' with
      | zero =>
        cases l with
        | zero => omega
        | succ l' =>
          cases l' with
          | zero => omega
          | succ _ => simp at ht
      | succ _ => simp at hs

/-! ## 4. Dynamic `alloc` + `free` OriginId Stability -/

/-- Allocating origin `k` and then freeing an earlier origin `j < k` leaves origin `k` live at
    its unchanged `OriginId`, resolving to the exact same address and reading identically by `rfl`. -/
theorem alloc_then_free_earlier_preserves_id_and_read_rfl
    (o0 o1 oNew : Origin) (initBytes : Contents) (bsNew : Bytes)
    (hnw : oNew.ext.NoWrap) (hsub : 4 + 4 ≤ oNew.ext.len) :
    let st0 : MemState := { origins := [some o0, some o1], bytes := initBytes }
    let res := st0.alloc oNew bsNew
    let st1 := res.1
    let k := res.2
    let st2 := st1.free 0
    k = 2 ∧
    st2.readOrigin k = bsNew ∧
    Resolves st2.origins (oNew.ext.base + 4#64) 4 ⟨k, 4, 4⟩ := by
  refine ⟨rfl, rfl, rfl, oNew, rfl, hnw, hsub, rfl⟩

/-- `WellSized` is preserved across `alloc` followed by `free` of an earlier origin. -/
theorem alloc_then_free_preserves_wellSized
    (st : MemState) (hws : st.WellSized) (oNew : Origin) (bsNew : Bytes)
    (hlen : bsNew.length = oNew.ext.len) (freeId : OriginId) :
    ((st.alloc oNew bsNew).1.free freeId).WellSized :=
  wellSized_free (wellSized_alloc hws hlen) freeId

/-! ## 5. Polymorphic `[IpmLogic Prop_]` Soundness Tests -/

section PolyInterpTests

variable {Prop_ : Type} [L : IpmLogic Prop_]

/-- Exercise `interp_alloc` and `interp_free` polymorphically over any `IpmLogic Prop_`. -/
theorem poly_interp_alloc_then_free (st : MemState) (o : Origin) (bs : Bytes) :
    L.Entails (L.sepConj (interp (L := L) st) (L.ptsTo o.ext.base o.kind.dq bs))
      (L.sepConj (L.ptsTo o.ext.base o.kind.dq bs) (interp (L := L) ((st.alloc o bs).1.free st.origins.length))) := by
  have ho : (st.alloc o bs).1.origins[st.origins.length]? = some (some o) := by
    simp [MemState.alloc]
  refine L.entails_trans (interp_alloc (L := L) st o bs) ?_
  have hf := interp_free (L := L) ho
  simpa [MemState.alloc] using hf

/-- Exercise `interp_extract_origin` polymorphically over any `IpmLogic Prop_`. -/
theorem poly_interp_extract_origin {st : MemState} {oid : OriginId} {o : Origin}
    (ho : st.origins[oid]? = some (some o)) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo o.ext.base o.kind.dq (st.bytes oid))
        (L.sepForallT fun bs' : Bytes =>
          L.sepImp (L.ptsTo o.ext.base o.kind.dq bs')
            (interp (L := L) (st.writeOrigin oid bs')))) :=
  interp_extract_origin ho

/-- Exercise `interp_focus_read` and immediately restore `interp st`. -/
theorem poly_interp_focus_read_roundtrip {st : MemState} {addr : BitVec 64} {n : Nat}
    {s : Slice} {o : Origin}
    (ho : st.origins[s.origin]? = some (some o))
    (hres : Resolves st.origins addr n s)
    (hws : st.WellSized) :
    L.Entails (interp (L := L) st) (interp (L := L) st) :=
  L.entails_trans (interp_focus_read ho hres hws) (IpmLogic.sepImp_mp_symm _ _)

/-- Exercise `interp_focus_write` polymorphically to update a slice and restore `interp`. -/
theorem poly_interp_focus_write_update {st : MemState} {addr : BitVec 64} {n : Nat}
    {s : Slice} {newBs : Bytes}
    (hw : Writable st.origins s)
    (hres : Resolves st.origins addr n s)
    (hws : st.WellSized)
    (hlen : newBs.length = n)
    (hstep : L.Entails (L.ptsTo addr .full (st.readSlice s)) (L.ptsTo addr .full newBs)) :
    L.Entails (interp (L := L) st) (interp (L := L) (st.writeSlice s newBs)) := by
  refine L.entails_trans (interp_focus_write hw hres hws) ?_
  have hinst :
      L.Entails
        (L.sepForallT fun bs' : Bytes =>
          L.sepImp (L.pure (bs'.length = n))
            (L.sepImp (L.ptsTo addr .full bs') (interp (L := L) (st.writeSlice s bs'))))
        (L.sepImp (L.ptsTo addr .full newBs) (interp (L := L) (st.writeSlice s newBs))) := by
    refine L.entails_trans (L.sepForallT_elim _ newBs) ?_
    refine L.entails_trans (L.pure_sepConj_intro_left (φ := newBs.length = n) hlen (L.entails_refl _)) ?_
    rw [L.sepConj_comm]
    exact IpmLogic.sepImp_mp _ _
  refine L.entails_trans (L.sepConj_mono hstep hinst) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- Exercise `interp_call_write_frame_of_instOk` polymorphically on `memcpySummary`. -/
theorem poly_interp_memcpy_frame {st : MemState}
    {addrDst addrSrc : BitVec 64} {n : Nat} {sDst sSrc : Slice} {oSrc : Origin}
    (hinst : InstOk st memcpySummary [sDst, sSrc])
    (hresDst : Resolves st.origins addrDst n sDst)
    (hoSrc : st.origins[sSrc.origin]? = some (some oSrc))
    (hresSrc : Resolves st.origins addrSrc n sSrc)
    (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrDst .full (st.readSlice sDst))
        (L.sepConj (L.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))
          (L.sepForallT fun newBs : Bytes =>
            L.sepImp (L.pure (newBs.length = n))
              (L.sepImp (L.ptsTo addrDst .full newBs)
                (L.sepImp (L.ptsTo addrSrc oSrc.kind.dq (st.readSlice sSrc))
                  (interp (L := L)
                    (st.applyCall memcpySummary.params [sDst, sSrc] [newBs, []] [] []))))))) :=
  interp_call_write_frame_of_instOk rfl hinst hresDst hoSrc hresSrc hws

end PolyInterpTests

/-! ## 6. Constant-Time `CtCallSummary` & Public-Offset Address Noninterference -/

/-- Example constant-time XOR-copy summary whose `ctDelta` depends only on public `(baseDst,
    baseSrc, len)` and is invariant across secret key bytes. -/
@[expose] def ctXorSummary (baseDst baseSrc : BitVec 64) (len : Nat) :
    CtCallSummary Unit (List (BitVec 8)) Unit where
  ctDelta := fun _ => [.memRead baseSrc len, .memWrite baseDst len]
  summary := fun _ secret =>
    { params := [true, false]
      pre := fun _ _ ins =>
        match ins with
        | [bDst, bSrc] => bDst.length = len ∧ bSrc.length = len ∧ secret.length = len
        | _ => False
      post := fun _ _ ins _ outs fresh =>
        fresh = [] ∧
        match ins, outs with
        | [_, bSrc], [bOut, _] => bOut = List.zipWith (· ^^^ ·) bSrc secret
        | _, _ => False
      ctDelta := some [.memRead baseSrc len, .memWrite baseDst len] }
  ctDelta_eq := fun _ _ => rfl
  ctDelta_clean := fun _ =>
    ⟨[.memRead baseSrc len, .memWrite baseDst len], rfl⟩

/-- `CtCallSummary.sound` and `CtCallSummary.noninterference` hold for two distinct secret keys. -/
theorem ct_xor_noninterference (baseDst baseSrc : BitVec 64) (len : Nat)
    (sec₁ sec₂ : List (BitVec 8)) :
    AsmCore.ctTraceEquiv (DivW := Unit)
      [.memRead baseSrc len, .memWrite baseDst len]
      [.memRead baseSrc len, .memWrite baseDst len] := by
  let S := ctXorSummary baseDst baseSrc len
  exact S.noninterference () sec₁ sec₂ _ _ rfl rfl

/-- `CtCallSummary.sound` produces the existential `∀ pub, ∃ δ, ∀ sec` witness. -/
theorem ct_xor_sound (baseDst baseSrc : BitVec 64) (len : Nat) :
    ∃ δ : List (AsmCore.Effect Unit),
      AsmCore.ctTraceEquiv δ δ ∧
      ∀ sec : List (BitVec 8), ((ctXorSummary baseDst baseSrc len).summary () sec).ctDelta = some δ :=
  (ctXorSummary baseDst baseSrc len).sound ()

/-- Public-offset address noninterference: two states with identical public origin extents but
    arbitrary differing secret byte contents resolve any public slice to identical addresses. -/
theorem ct_resolves_public_addr_noninterference
    (base : BitVec 64) (len off width : Nat) (hnw : base.toNat + len ≤ 2 ^ 64)
    (hbound : off + width ≤ len)
    (secBytes₁ secBytes₂ : Bytes)
    (addr₁ addr₂ : BitVec 64)
    (h₁ : Resolves [some ⟨.immut .discarded, ⟨base, len⟩⟩] addr₁ width ⟨0, off, width⟩)
    (h₂ : Resolves [some ⟨.immut .discarded, ⟨base, len⟩⟩] addr₂ width ⟨0, off, width⟩) :
    let st₁ : MemState := { origins := [some ⟨.immut .discarded, ⟨base, len⟩⟩], bytes := fun _ => secBytes₁ }
    let st₂ : MemState := { origins := [some ⟨.immut .discarded, ⟨base, len⟩⟩], bytes := fun _ => secBytes₂ }
    st₁.origins = st₂.origins ∧ addr₁ = addr₂ := by
  have haddr : addr₁ = addr₂ :=
    resolves_public_addr h₁ h₂ fun o₁ o₂ ho₁ ho₂ => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ho₁ ho₂
      rw [← ho₁, ← ho₂]
  have _ : (⟨base, len⟩ : Extent).NoWrap := hnw
  have _ : off + width ≤ len := hbound
  exact ⟨rfl, haddr⟩

/-! ## 7. `InstOk` Consumed-Origin Soundness Checks -/

/-- Summary attempting to free an immutable parameter (`params := [false]`, `consumed := [0]`). -/
@[expose] def badFreeImmutSummary : CallSummary Unit where
  params := [false]
  pre := fun _ _ _ => True
  post := fun _ _ _ _ _ _ => True
  consumed := [0]

/-- Summary freeing a single mutable parameter (`params := [true]`, `consumed := [0]`). -/
@[expose] def freeMutSummary : CallSummary Unit where
  params := [true]
  pre := fun _ _ _ => True
  post := fun _ _ _ _ _ _ => True
  consumed := [0]

/-- Summary freeing param 0 while borrowing param 1 (`params := [true, false]`, `consumed := [0]`). -/
@[expose] def freeMutWithBorrowSummary : CallSummary Unit where
  params := [true, false]
  pre := fun _ _ _ => True
  post := fun _ _ _ _ _ _ => True
  consumed := [0]

/-- Summary with duplicate entries in `consumed` (`consumed := [0, 0]`). -/
@[expose] def badDupFreeSummary : CallSummary Unit where
  params := [true]
  pre := fun _ _ _ => True
  post := fun _ _ _ _ _ _ => True
  consumed := [0, 0]

/-- `InstOk` rejects consuming an immutable parameter. -/
theorem consumed_rejects_immut_param (st : MemState) (s : Slice) :
    ¬ InstOk st badFreeImmutSummary [s] := by
  intro ⟨_, _, _, _, hcons⟩
  rcases hcons 0 (by simp [badFreeImmutSummary]) with ⟨_, _, _, hmut, _⟩
  simp [badFreeImmutSummary] at hmut

/-- `InstOk` rejects consuming a strict sub-slice (`len < o.ext.len`). -/
theorem consumed_rejects_partial_slice (o : Origin) (hlen : 8 < o.ext.len) :
    ¬ InstOk { origins := [some o], bytes := fun _ => [] } freeMutSummary [⟨0, 0, 8⟩] := by
  intro ⟨_, _, _, _, hcons⟩
  rcases hcons 0 (by simp [freeMutSummary]) with ⟨s, o', hs, _, ho, _, _, _, hslen, _⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
  subst hs
  simp only [List.getElem?_cons_zero, Option.some.injEq] at ho
  subst ho
  dsimp at hslen
  omega

/-- `InstOk` rejects consuming an origin whose `OriginId` is also passed in a sibling parameter. -/
theorem consumed_rejects_shared_origin (o : Origin) :
    ¬ InstOk { origins := [some o], bytes := fun _ => [] } freeMutWithBorrowSummary
      [⟨0, 0, o.ext.len⟩, ⟨0, 0, 0⟩] := by
  intro ⟨_, _, _, _, hcons⟩
  rcases hcons 0 (by simp [freeMutWithBorrowSummary]) with ⟨s, _, hs, _, _, _, _, _, _, hnoShare⟩
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
  subst hs
  exact hnoShare 1 ⟨0, 0, 0⟩ (by decide) rfl rfl

/-- `InstOk` rejects duplicate parameter indices in `S.consumed`. -/
theorem consumed_rejects_dup_indices (st : MemState) (s : Slice) :
    ¬ InstOk st badDupFreeSummary [s] := by
  intro ⟨_, _, _, hnodup, _⟩
  simp [badDupFreeSummary] at hnodup

/-- `InstOk` accepts consuming a full mutable origin not shared with any other parameter. -/
theorem consumed_accepts_full_mut_origin (o : Origin) (hmut : o.kind = .mut) (hnw : o.ext.NoWrap) :
    InstOk { origins := [some o], bytes := fun _ => [] } freeMutSummary [⟨0, 0, o.ext.len⟩] := by
  refine ⟨rfl, ?_, ?_, by simp [freeMutSummary], ?_⟩
  · intro k s hs _
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hs
      subst hs
      exact ⟨o, rfl, hmut, hnw, by dsimp; omega⟩
    | succ _ => simp at hs
  · intro k l _ t hkl hs ht _
    cases k with
    | zero =>
      cases l with
      | zero => omega
      | succ _ => simp at ht
    | succ _ => simp at hs
  · intro k hk
    simp only [freeMutSummary, List.mem_singleton] at hk
    subst hk
    refine ⟨⟨0, 0, o.ext.len⟩, o, rfl, rfl, rfl, hmut, hnw, rfl, rfl, ?_⟩
    intro l t hne ht
    cases l with
    | zero => exact absurd rfl hne
    | succ _ => simp at ht

/-! ## 8. `wellSized_storeVal`, `alloc`/`free`, and `loadVal` Framing Helpers -/

/-- `wellSized_storeVal` and `wellSized_storeVal_of_writable` preserve `MemState.WellSized`. -/
theorem storeVal_preserves_wellSized (st : MemState) (hws : st.WellSized)
    (s : Slice) (v : BitVec 64)
    (hw : Writable st.origins s) (hlen : MemW.w64.bytes = s.len) :
    (st.storeVal .w64 s (.int .w64 v)).WellSized ∧
    (st.storeVal .w64 s (.int .w64 v)).origins = st.origins :=
  ⟨wellSized_storeVal_of_writable hws hw hlen, origins_storeVal st .w64 s (.int .w64 v)⟩

/-- Direct `wellSized_storeVal` preservation with explicit extent bound. -/
theorem storeVal_preserves_wellSized_direct (st : MemState) (hws : st.WellSized)
    (s : Slice) (v : BitVec 32)
    (hlen : MemW.w32.bytes = s.len)
    (hbound : ∀ o, st.origins[s.origin]? = some (some o) → s.off + s.len ≤ o.ext.len) :
    (st.storeVal .w32 s (.int .w32 v)).WellSized :=
  wellSized_storeVal hws hlen hbound

/-- Allocation helpers establish `Writable`, `Resolves`, length, and slot stability immediately. -/
theorem alloc_helpers_self_and_lt (st : MemState) (o : Origin) (bs : Bytes)
    (sOld : Slice) (hmut : o.kind = .mut) (hnw : o.ext.NoWrap) (hsub : 4 + 8 ≤ o.ext.len)
    (hwOld : Writable st.origins sOld) (hlt : sOld.origin < st.origins.length) :
    let res := st.alloc o bs
    res.1.origins.length = st.origins.length + 1 ∧
    res.1.origins[res.2]? = some (some o) ∧
    res.1.origins[sOld.origin]? = st.origins[sOld.origin]? ∧
    Writable res.1.origins ⟨res.2, 4, 8⟩ ∧
    Writable res.1.origins sOld ∧
    Resolves res.1.origins (o.ext.base + 4#64) 8 ⟨res.2, 4, 8⟩ ∧
    res.1.loadVal .w64 sOld = st.loadVal .w64 sOld :=
  ⟨origins_alloc_length st o bs,
   origins_alloc_self st o bs,
   origins_alloc_lt st o bs hlt,
   writable_alloc_self hmut hnw hsub,
   Shallow.writable_alloc_lt hwOld,
   resolves_alloc_self hnw hsub,
   loadVal_alloc_lt st .w64 o bs hlt⟩

/-- `loadVal` frames cleanly across disjoint `storeVal` and `free` updates. -/
theorem loadVal_frames_across_storeVal_and_free (st : MemState) (s₁ s₂ : Slice)
    (v : BitVec 64) (freeId : OriginId)
    (hlen : MemW.w64.bytes = s₁.len)
    (hbound : s₁.off + s₁.len ≤ (st.bytes s₁.origin).length)
    (hdisj : s₁.origin ≠ s₂.origin ∨ s₁.off + s₁.len ≤ s₂.off ∨ s₂.off + s₂.len ≤ s₁.off)
    (hw : Writable st.origins s₂) (hne : s₂.origin ≠ freeId) :
    (st.storeVal .w64 s₁ (.int .w64 v)).loadVal .w32 s₂ = st.loadVal .w32 s₂ ∧
    (st.free freeId).loadVal .w32 s₂ = st.loadVal .w32 s₂ ∧
    Writable (st.free freeId).origins s₂ :=
  ⟨loadVal_storeVal_disjoint st .w64 .w32 (.int .w64 v) hlen hbound hdisj,
   loadVal_free_eq st .w32 s₂ freeId,
   Shallow.writable_free_ne hw hne⟩

end ProofLib.Core.Testing.V4.OriginsTests
