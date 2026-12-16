/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.VDec.Extract.MonadicRefinesCore
public import ProofLib.VDec.Transfer.ImperativeCore

/-!
# Architecture-Neutral Memory Intrinsic Rules (`VDec.Transfer.MemIntrinsicsCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, `0` TCB edits).
- **Purpose**: Architecture-neutral core of `VDec.Transfer.MemIntrinsics` (zero `AtomSep`/`SepProp`
  imports): provides smart constructors (`fillRegionM`, `copyRegionM`, `cmpRegionM`),
  arbitrary-length region slice lookup and non-overlapping copy models (`readSliceRO`,
  `readSliceRW`, `readSliceState`, `findRWRegionIdx`, `copyRegionNonOverlapRW`),
  architecture-neutral `IRCallSpecW W` contracts (`memsetCallSpecW`, `memcpyCallSpecW`,
  `memcmpCallSpecW`), and region-level `MProgOkW` rules (`MProgOkW.call_memset`,
  `MProgOkW.fillRegionM_bind`, `MProgOkW.call_memcpy_ro_rw`, `MProgOkW.call_memcpy_rw_rw_lt`,
  `MProgOkW.call_rw_slice_borrow`) for any `W : VDecWorld`.
-/

public section

set_option autoImplicit false

namespace VDec.Transfer

open AsmCore AtomSep VDec.IR VDec.Extract VDec.High

/-! ## Smart Constructors & Arbitrary-Length Region Slice Models -/

/-- First-class `memset` intrinsic in `MProg` returning `dst`. -/
@[expose] def fillRegionM (sym : SymId) (dst c n : BitVec 64) : MProg (BitVec 64) :=
  doCall1 sym [.i64 dst, .i64 c, .i64 n]

/-- First-class `memcpy` intrinsic in `MProg` returning `dst`. -/
@[expose] def copyRegionM (sym : SymId) (dst src n : BitVec 64) : MProg (BitVec 64) :=
  doCall1 sym [.i64 dst, .i64 src, .i64 n]

/-- First-class `memcmp`/`bcmp` intrinsic in `MProg` returning status (`r0.truncate 32 == 0 ↔ bs1 = bs2`). -/
@[expose] def cmpRegionM (sym : SymId) (p1 p2 n : BitVec 64) : MProg (BitVec 64) :=
  doCall1 sym [.i64 p1, .i64 p2, .i64 n]

/-- Arbitrary-length byte-slice lookup in read-only regions. -/
@[expose] def readSliceRO (ro : List ReadRegion) (addr : BitVec 64) (len : Nat) :
    Option (List (BitVec 8)) :=
  match ro with
  | [] => none
  | (base, bs) :: rest =>
      let off := (addr - base).toNat
      if decide (off + len ≤ bs.length) then
        some ((bs.drop off).take len)
      else
        readSliceRO rest addr len

/-- Arbitrary-length byte-slice lookup in read-write regions. -/
@[expose] def readSliceRW (rw : List RWRegion) (addr : BitVec 64) (len : Nat) : ReadRWResult :=
  match rw with
  | [] => .miss
  | (base, obs) :: rest =>
      let off := (addr - base).toNat
      if decide (off + len ≤ obs.length) then
        match readOptBytes (readOptSlice obs off len) with
        | some bs => .hit bs
        | none => .uninit
      else
        readSliceRW rest addr len

/-- Arbitrary-length byte-slice lookup across `(ro, rw)` (`rw` first, falling back to `ro`). -/
@[expose] def readSliceState (ro : List ReadRegion) (rw : List RWRegion)
    (addr : BitVec 64) (len : Nat) : Option (List (BitVec 8)) :=
  match readSliceRW rw addr len with
  | .hit bs => some bs
  | .uninit => none
  | .miss => readSliceRO ro addr len

/-- Find the first `RWRegion` index containing `[addr, addr + len)`. -/
@[expose] def findRWRegionIdx (rw : List RWRegion) (addr : BitVec 64) (len : Nat) : Option Nat :=
  match rw with
  | [] => none
  | (base, obs) :: rest =>
      let off := (addr - base).toNat
      if decide (off + len ≤ obs.length) then some 0
      else (findRWRegionIdx rest addr len).map (· + 1)

/-- Non-overlapping region-level `memcpy` update on `(ro, rw)`. -/
@[expose] def copyRegionNonOverlapRW (ro : List ReadRegion) (rw : List RWRegion)
    (dst src : BitVec 64) (n : Nat) : Option (List (BitVec 8) × List RWRegion) :=
  match readSliceRW rw src n with
  | .uninit => none
  | .miss =>
      match readSliceRO ro src n with
      | none => none
      | some srcBs =>
          (writeRWRegions rw dst srcBs).map fun rw' => (srcBs, rw')
  | .hit srcBs =>
      match findRWRegionIdx rw src n, findRWRegionIdx rw dst n with
      | some si, some di =>
          let nonOverlap :=
            if si != di then true
            else
              match rw[si]? with
              | some (base, _) =>
                  let sOff := (src - base).toNat
                  let dOff := (dst - base).toNat
                  decide (dOff + n ≤ sOff ∨ sOff + n ≤ dOff)
              | none => false
          if nonOverlap then
            (writeRWRegions rw dst srcBs).map fun rw' => (srcBs, rw')
          else none
      | _, _ => none

/-! ## Architecture-Neutral `IRCallSpecW W` Contracts -/

/-- Architecture-neutral `IRCallSpecW` contract for `memset(dst, c, n)` on uninitialized destination
    memory. -/
@[expose] def memsetCallSpecW (W : VDecWorld) : IRCallSpecW W where
  pre := fun args =>
    match args with
    | [.i64 dst, .i64 _, .i64 n] =>
        W.sepConj (W.pure (dst.toNat + n.toNat ≤ 2 ^ 64)) (W.ptsToUninit dst n.toNat)
    | _ => W.pure False
  post := fun args rv =>
    match args, rv with
    | [.i64 dst, .i64 c, .i64 n], [.i64 r0] =>
        W.sepConj (W.ptsTo dst .full (List.replicate n.toNat (c.truncate 8))) (W.pure (r0 = dst))
    | _, _ => W.pure False

/-- Architecture-neutral `IRCallSpecW` contract for non-overlapping `memcpy(dst, src, n)`. -/
@[expose] def memcpyCallSpecW (W : VDecWorld) (dq : Dfrac) (srcBs : List (BitVec 8)) :
    IRCallSpecW W where
  pre := fun args =>
    match args with
    | [.i64 dst, .i64 src, .i64 n] =>
        W.sepConj
          (W.pure (srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64))
          (W.sepConj (W.ptsToUninit dst n.toNat) (W.ptsTo src dq srcBs))
    | _ => W.pure False
  post := fun args rv =>
    match args, rv with
    | [.i64 dst, .i64 src, .i64 _], [.i64 r0] =>
        W.sepConj (W.ptsTo dst .full srcBs)
          (W.sepConj (W.ptsTo src dq srcBs) (W.pure (r0 = dst)))
    | _, _ => W.pure False

/-- Architecture-neutral `IRCallSpecW` contract for `memcmp` / `bcmp(p1, p2, n)`. -/
@[expose] def memcmpCallSpecW (W : VDecWorld) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    IRCallSpecW W where
  pre := fun args =>
    match args with
    | [.i64 p1, .i64 p2, .i64 n] =>
        W.sepConj
          (W.pure (bs1.length = n.toNat ∧ bs2.length = n.toNat ∧
            p1.toNat + n.toNat ≤ 2 ^ 64 ∧ p2.toNat + n.toNat ≤ 2 ^ 64))
          (W.sepConj (W.ptsTo p1 dq1 bs1) (W.ptsTo p2 dq2 bs2))
    | _ => W.pure False
  post := fun args rv =>
    match args, rv with
    | [.i64 p1, .i64 p2, .i64 _], [.i64 r0] =>
        W.sepConj (W.ptsTo p1 dq1 bs1)
          (W.sepConj (W.ptsTo p2 dq2 bs2) (W.pure ((r0.truncate 32 == 0#32) = decide (bs1 = bs2))))
    | _, _ => W.pure False

/-! ## Architecture-Neutral Focusing & VA-Bound Helpers (`VDecWorld`) -/

private theorem bv64_addr_add_le_pow64_of_va (W : VDecWorld) {base addr : BitVec 64}
    {total len : Nat}
    (hbnd : (addr - base).toNat + len ≤ total)
    (hva : base.toNat + total ≤ W.vaLimit) :
    addr.toNat + len ≤ 2 ^ 64 := by
  have hlim : W.vaLimit ≤ 2 ^ 64 := W.vaLimit_le
  by_cases hlen : len = 0
  · subst hlen; have := addr.isLt; omega
  · have hsub : (addr - base).toNat = (2 ^ 64 - base.toNat + addr.toNat) % 2 ^ 64 :=
      BitVec.toNat_sub addr base
    have hbase : base.toNat < 2 ^ 64 := base.isLt
    have haddr : addr.toNat < 2 ^ 64 := addr.isLt
    by_cases hle : base.toNat ≤ addr.toNat
    · have hoff : (addr - base).toNat = addr.toNat - base.toNat := by
        have h1 : 2 ^ 64 - base.toNat + addr.toNat = (addr.toNat - base.toNat) + 2 ^ 64 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hsub
        exact hsub
      omega
    · have hmod : (2 ^ 64 - base.toNat + addr.toNat) % 2 ^ 64 =
          2 ^ 64 - base.toNat + addr.toNat := Nat.mod_eq_of_lt (by omega)
      rw [hmod] at hsub
      omega

private theorem rwRegionsOwnW_va_bound_write (W : VDecWorld) {rw rw' : List RWRegion}
    {dst : BitVec 64} {patch : List (BitVec 8)}
    (hw : writeRWRegions rw dst patch = some rw') :
    W.Entails (rwRegionsOwnW W rw) (W.pure (dst.toNat + patch.length ≤ 2 ^ 64)) := by
  induction rw generalizing rw' with
  | nil => simp [writeRWRegions] at hw
  | cons hd rest ih =>
      rcases hd with ⟨base, obs⟩
      dsimp only [writeRWRegions] at hw
      by_cases hfit : (dst - base).toNat + patch.length ≤ obs.length
      · dsimp only [rwRegionsOwnW]
        by_cases hlen : patch.length = 0
        · exact W.pure_intro (by have := dst.isLt; omega)
        · have hpos : 0 < obs.length := by omega
          refine W.entails_trans (W.sepConj_elim_left _ _)
            (W.entails_trans (rwBytesOwnW_va_bound (W := W) hpos)
              (W.pure_elim fun hva => W.pure_intro (bv64_addr_add_le_pow64_of_va W hfit hva)))
      · have hdec : decide ((dst - base).toNat + patch.length ≤ obs.length) = false :=
          decide_eq_false hfit
        simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hw
        cases hrest : writeRWRegions rest dst patch with
        | none => simp [hrest] at hw
        | some rest' =>
            dsimp only [rwRegionsOwnW]
            exact W.entails_trans (W.sepConj_elim_right _ _) (ih hrest)

private theorem regionsOwnW_append (W : VDecWorld) (r1 r2 : List SepRegion) :
    regionsOwnW W (r1 ++ r2) = W.sepConj (regionsOwnW W r1) (regionsOwnW W r2) := by
  induction r1 with
  | nil => simp only [List.nil_append, regionsOwnW, W.emp_sepConj]
  | cons hd rest ih =>
      rcases hd with ⟨a, dq, bs⟩
      simp only [List.cons_append, regionsOwnW, ih, W.sepConj_assoc]

private theorem regionsOwnW_split_elem (W : VDecWorld) (ro : List SepRegion)
    {i : Nat} (hi : i < ro.length) :
    regionsOwnW W ro =
      W.sepConj (regionsOwnW W (ro.take i))
        (W.sepConj (W.ptsTo ro[i].1 ro[i].2.1 ro[i].2.2) (regionsOwnW W (ro.drop (i + 1)))) := by
  have hsplit : ro = ro.take i ++ [ro[i]] ++ ro.drop (i + 1) := by
    have := List.take_append_drop i ro
    have hdrop : ro.drop i = ro[i] :: ro.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop] at this
    rw [List.append_assoc]; exact this.symm
  conv => lhs; rw [hsplit]
  rw [regionsOwnW_append, regionsOwnW_append]
  dsimp only [regionsOwnW]
  rw [W.sepConj_emp, W.sepConj_assoc]

private theorem rwRegionsOwnW_split_elem (W : VDecWorld) (rw : List RWRegion)
    {i : Nat} (hi : i < rw.length) :
    rwRegionsOwnW W rw =
      W.sepConj (rwRegionsOwnW W (rw.take i))
        (W.sepConj (rwBytesOwnW W rw[i].1 rw[i].2) (rwRegionsOwnW W (rw.drop (i + 1)))) := by
  have hsplit : rw = rw.take i ++ [rw[i]] ++ rw.drop (i + 1) := by
    have := List.take_append_drop i rw
    have hdrop : rw.drop i = rw[i] :: rw.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [hdrop] at this
    rw [List.append_assoc]; exact this.symm
  conv => lhs; rw [hsplit]
  rw [rwRegionsOwnW_append, rwRegionsOwnW_append]
  dsimp only [rwRegionsOwnW]
  rw [W.sepConj_emp, W.sepConj_assoc]

private theorem rwRegionsOwnW_set_eq (W : VDecWorld) (rw : List RWRegion)
    {i : Nat} (hi : i < rw.length) (reg : RWRegion) :
    rwRegionsOwnW W (rw.set i reg) =
      W.sepConj (rwRegionsOwnW W (rw.take i))
        (W.sepConj (rwBytesOwnW W reg.1 reg.2) (rwRegionsOwnW W (rw.drop (i + 1)))) := by
  have hlen : i < (rw.set i reg).length := by simp [hi]
  rw [rwRegionsOwnW_split_elem W (rw.set i reg) hlen]
  have htake : (rw.set i reg).take i = rw.take i := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.getElem_take, List.getElem_set]
      have hne : i ≠ k := by simp at hk1; omega
      simp [hne]
  have hdrop : (rw.set i reg).drop (i + 1) = rw.drop (i + 1) := by
    apply List.ext_getElem
    · simp
    · intro k _ _
      simp only [List.getElem_drop, List.getElem_set]
      have hne : i ≠ i + 1 + k := by omega
      simp [hne]
  rw [htake, hdrop, List.getElem_set_self hlen]

private theorem ptsTo_focus_slice_vaW (W : VDecWorld) {base addr : BitVec 64} {dq : Dfrac}
    {fullBs : List (BitVec 8)} {len : Nat}
    (hbnd : (addr - base).toNat + len ≤ fullBs.length) :
    ∃ R : W.Prop_,
      ((fullBs.drop (addr - base).toNat).take len).length = len ∧
      W.Entails (W.ptsTo base dq fullBs)
        (W.sepConj (W.ptsTo addr dq ((fullBs.drop (addr - base).toNat).take len)) R) ∧
      W.Entails (W.sepConj (W.ptsTo addr dq ((fullBs.drop (addr - base).toNat).take len)) R)
        (W.ptsTo base dq fullBs) ∧
      W.Entails (W.ptsTo base dq fullBs) (W.pure (addr.toNat + len ≤ 2 ^ 64)) := by
  have haddr : addr = base + BitVec.ofNat 64 (addr - base).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  obtain ⟨R, hfwd, hbwd⟩ := W.ptsTo_focus haddr hbnd
  have hlen : ((fullBs.drop (addr - base).toNat).take len).length = len :=
    AtomSep.Pure.readSlice_length hbnd
  have hva : W.Entails (W.ptsTo base dq fullBs) (W.pure (addr.toNat + len ≤ 2 ^ 64)) := by
    by_cases h0 : len = 0
    · exact W.pure_intro (by have := addr.isLt; omega)
    · have hne : fullBs ≠ [] := fun hnil => by simp [hnil] at hbnd; omega
      exact W.entails_trans (W.ptsTo_va_bound hne)
        (W.pure_elim fun h => W.pure_intro (bv64_addr_add_le_pow64_of_va W hbnd h))
  exact ⟨R, hlen, hfwd, hbwd, hva⟩

private theorem rwBytesOwnW_focus_single_write_va (W : VDecWorld) {base dst : BitVec 64}
    {obs : List (Option (BitVec 8))} {patch : List (BitVec 8)}
    (hbnd : (dst - base).toNat + patch.length ≤ obs.length) :
    ∃ R : W.Prop_,
      W.Entails (rwBytesOwnW W base obs) (W.bupd (W.sepConj (W.ptsToUninit dst patch.length) R)) ∧
      W.Entails (W.sepConj (W.ptsTo dst .full patch) R)
        (rwBytesOwnW W base (writeOptSlice obs (dst - base).toNat (patch.map some))) ∧
      W.Entails (rwBytesOwnW W base obs) (W.pure (dst.toNat + patch.length ≤ 2 ^ 64)) := by
  have hw : writeRWRegions [(base, obs)] dst patch =
      some [(base, writeOptSlice obs (dst - base).toNat (patch.map some))] := by
    dsimp only [writeRWRegions]
    have hdec : decide ((dst - base).toNat + patch.length ≤ obs.length) = true := by simpa using hbnd
    simp only [hdec, ↓reduceIte]
  rcases writeRWRegions_soundW (W := W) hw with ⟨R, h1, h2⟩
  have hva := rwRegionsOwnW_va_bound_write W hw
  dsimp only [rwRegionsOwnW] at h1 h2 hva
  rw [W.sepConj_emp] at h1 h2 hva
  exact ⟨R, h1, h2, hva⟩

private theorem rwBytesOwnW_focus_single_read_va (W : VDecWorld) {base src : BitVec 64}
    {obs : List (Option (BitVec 8))} {len : Nat} {bs : List (BitVec 8)}
    (hbnd : (src - base).toNat + len ≤ obs.length)
    (hopt : readOptBytes (readOptSlice obs (src - base).toNat len) = some bs) :
    ∃ R : W.Prop_,
      bs.length = len ∧
      W.Entails (rwBytesOwnW W base obs) (W.sepConj (W.ptsTo src .full bs) R) ∧
      W.Entails (W.sepConj (W.ptsTo src .full bs) R) (rwBytesOwnW W base obs) ∧
      W.Entails (rwBytesOwnW W base obs) (W.pure (src.toNat + len ≤ 2 ^ 64)) := by
  have hr : readRWRegionsN [(base, obs)] src len = .hit bs := by
    dsimp only [readRWRegionsN]
    have hdec : decide ((src - base).toNat + len ≤ obs.length) = true := by simpa using hbnd
    simp only [hdec, ↓reduceIte, hopt]
  rcases readRWRegionsN_soundW (W := W) hr with ⟨R, hlen, h1, h2⟩
  have hva : W.Entails (rwBytesOwnW W base obs) (W.pure (src.toNat + len ≤ 2 ^ 64)) := by
    by_cases h0 : len = 0
    · exact W.pure_intro (by have := src.isLt; omega)
    · exact W.entails_trans (rwBytesOwnW_va_bound (W := W) (by omega))
        (W.pure_elim fun h => W.pure_intro (bv64_addr_add_le_pow64_of_va W hbnd h))
  dsimp only [rwRegionsOwnW] at h1 h2
  rw [W.sepConj_emp] at h1 h2
  exact ⟨R, hlen, h1, h2, hva⟩

/-! ## Region-Level `MProgOkW` Rules (`memset`, Indexed `memcpy`, & Slice Borrow) -/

/-- Direct `MProgOkW` rule for `memset(dst, c, n)` over any `W : VDecWorld`. -/
theorem MProgOkW.call_memset {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α : Type}
    {sym : SymId} {dst c n : BitVec 64}
    {k : List Val → MProg α} {rw rw' : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hcall : callees.hasCall sym (memsetCallSpecW W))
    (hfill : writeRWRegions rw dst (List.replicate n.toNat (c.truncate 8)) = some rw')
    (hk : MProgOkW W callees ro tailPost (k [.i64 dst]) rw' P Q) :
    MProgOkW W callees ro tailPost (.call sym [.i64 dst, .i64 c, .i64 n] 1 k) rw P Q := by
  rcases writeRWRegions_soundW (W := W) hfill with ⟨R, h1, h2⟩
  have hva := rwRegionsOwnW_va_bound_write W hfill
  simp only [List.length_replicate] at h1 hva
  refine MProgOkW.call hcall (R := W.sepConj R (W.sepConj (regionsOwnW W ro) P))
    (rwOf := fun _ => rw')
    (pOf := fun rv => W.sepConj (W.pure (rv = [.i64 dst])) P) ?_ ?_ ?_
  · dsimp only [memsetCallSpecW]
    refine W.entails_trans (W.sepConj_mono_left _ (W.assert_pure_left hva)) ?_
    rw [W.sepConj_assoc]
    refine W.pure_sepConj_elim_left fun hbound => ?_
    refine W.entails_trans (W.sepConj_mono_left _ h1) ?_
    refine W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_)
    rw [W.sepConj_assoc]
    exact W.pure_sepConj_intro_left hbound W.entails_refl |> fun h =>
      W.entails_trans h (W.entails_of_eq (W.sepConj_assoc _ _ _).symm)
  · intro rv hlen hall
    rcases rv with _ | ⟨v0, _ | _⟩ <;> simp at hlen
    rcases hall v0 (by simp) with ⟨r0, rfl⟩
    dsimp only [memsetCallSpecW]
    refine W.entails_trans ?_ (W.bupd_intro _)
    rw [W.sepConj_assoc, W.sepConj_left_comm (W.ptsTo dst .full _)]
    refine W.pure_sepConj_elim_left fun hr0 => ?_
    subst hr0
    rw [← W.sepConj_assoc]
    refine W.entails_trans (W.sepConj_mono_left _ h2) ?_
    exact W.sepConj_mono_right _ (W.sepConj_mono_right _ (W.pure_sepConj_intro_left rfl W.entails_refl))
  · intro rv _ _
    exact MProgOkW.pure_left fun heq => by subst heq; exact hk

/-- Continuation rule for `fillRegionM` (`memset`) over any `W : VDecWorld`. -/
theorem MProgOkW.fillRegionM_bind {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α : Type}
    {sym : SymId} {dst c n : BitVec 64}
    {k : BitVec 64 → MProg α} {rw rw' : List RWRegion} {P : W.Prop_}
    {Q : α → List RWRegion → W.Prop_}
    (hcall : callees.hasCall sym (memsetCallSpecW W))
    (hfill : writeRWRegions rw dst (List.replicate n.toNat (c.truncate 8)) = some rw')
    (hk : MProgOkW W callees ro tailPost (k dst) rw' P Q) :
    MProgOkW W callees ro tailPost ((fillRegionM sym dst c n).bind k) rw P Q := by
  simp only [fillRegionM, doCall1, MProg.call_bind]
  exact MProgOkW.call_memset hcall hfill (by simpa using hk)

/-- Indexed `ro → rw` `memcpy` rule over any `W : VDecWorld`: copies `n.toNat` bytes from `ro[si]`
    at `src` into `rw[di]` at `dst`. -/
theorem MProgOkW.call_memcpy_ro_rw {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α : Type}
    {sym : SymId} {dst src n : BitVec 64}
    {k : List Val → MProg α} {rw : List RWRegion}
    {si di : Nat} (hsi : si < ro.length) (hdi : di < rw.length)
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    (hcall : ∀ dq bs, callees.hasCall sym (memcpyCallSpecW W dq bs))
    (hsBnd : (src - ro[si].1).toNat + n.toNat ≤ ro[si].2.2.length)
    (hdBnd : (dst - rw[di].1).toNat + n.toNat ≤ rw[di].2.length)
    (hk : MProgOkW W callees ro tailPost (k [.i64 dst])
      (rw.set di (rw[di].1, writeOptSlice rw[di].2 (dst - rw[di].1).toNat
        (((ro[si].2.2.drop (src - ro[si].1).toNat).take n.toNat).map some)))
      P Q) :
    MProgOkW W callees ro tailPost (.call sym [.i64 dst, .i64 src, .i64 n] 1 k) rw P Q := by
  let srcBs := (ro[si].2.2.drop (src - ro[si].1).toNat).take n.toNat
  rcases ptsTo_focus_slice_vaW W (dq := ro[si].2.1) hsBnd with ⟨Rro, hlen, hro1, hro2, hvaSrc⟩
  rcases rwBytesOwnW_focus_single_write_va W (base := rw[di].1) (dst := dst) (obs := rw[di].2)
    (patch := srcBs) (by rw [hlen]; exact hdBnd) with ⟨Rrw, hrw1, hrw2, hvaDst⟩
  rw [hlen] at hrw1 hvaDst
  let Frame0 := W.sepConj (rwRegionsOwnW W (rw.take di))
    (W.sepConj (rwRegionsOwnW W (rw.drop (di + 1)))
      (W.sepConj (regionsOwnW W (ro.take si)) (regionsOwnW W (ro.drop (si + 1)))))
  have hsplitPre : ∀ (A B P' : W.Prop_),
      W.sepConj (W.sepConj (rwRegionsOwnW W (rw.take di)) (W.sepConj A (rwRegionsOwnW W (rw.drop (di + 1)))))
        (W.sepConj (W.sepConj (regionsOwnW W (ro.take si)) (W.sepConj B (regionsOwnW W (ro.drop (si + 1))))) P') =
      W.sepConj A (W.sepConj B (W.sepConj Frame0 P')) := by
    intro A B P'
    dsimp only [Frame0]
    rw [W.sepConj_left_comm (rwRegionsOwnW W (rw.take di)) A,
      W.sepConj_assoc A,
      W.sepConj_assoc (rwRegionsOwnW W (rw.take di)),
      W.sepConj_left_comm (regionsOwnW W (ro.take si)) B,
      W.sepConj_assoc B,
      W.sepConj_left_comm (rwRegionsOwnW W (rw.drop (di + 1))) B,
      W.sepConj_left_comm (rwRegionsOwnW W (rw.take di)) B]
    simp only [W.sepConj_assoc]
  refine MProgOkW.call (hcall ro[si].2.1 srcBs)
    (R := W.sepConj Rrw (W.sepConj Rro (W.sepConj Frame0 P)))
    (rwOf := fun _ =>
      rw.set di (rw[di].1, writeOptSlice rw[di].2 (dst - rw[di].1).toNat (srcBs.map some)))
    (pOf := fun rv => W.sepConj (W.pure (rv = [.i64 dst])) P) ?_ ?_ ?_
  · dsimp only [memcpyCallSpecW]
    rw [rwRegionsOwnW_split_elem W rw hdi, regionsOwnW_split_elem W ro hsi, hsplitPre]
    refine W.entails_trans (W.sepConj_mono_left _ (W.assert_pure_left hvaDst)) ?_
    rw [W.sepConj_assoc]
    refine W.pure_sepConj_elim_left fun hdva => ?_
    refine W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_left _ (W.assert_pure_left hvaSrc))) ?_
    rw [W.sepConj_assoc, W.sepConj_left_comm]
    refine W.pure_sepConj_elim_left fun hsva => ?_
    refine W.entails_trans (W.sepConj_mono hrw1 (W.sepConj_mono_left _ hro1)) ?_
    refine W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_)
    have hpure : srcBs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64 :=
      ⟨hlen, hdva, hsva⟩
    refine W.entails_trans (W.pure_sepConj_intro_left hpure W.entails_refl) ?_
    rw [W.sepConj_assoc (W.ptsToUninit dst n.toNat),
        W.sepConj_assoc (W.ptsTo src ro[si].2.1 srcBs),
        W.sepConj_left_comm Rrw (W.ptsTo src ro[si].2.1 srcBs),
        ← W.sepConj_assoc (W.ptsToUninit dst n.toNat),
        ← W.sepConj_assoc (W.pure _)]
    exact W.entails_refl
  · intro rv hrlen hall
    rcases rv with _ | ⟨v0, _ | _⟩ <;> simp at hrlen
    rcases hall v0 (by simp) with ⟨r0, rfl⟩
    dsimp only [memcpyCallSpecW]
    refine W.entails_trans ?_ (W.bupd_intro _)
    rw [rwRegionsOwnW_set_eq W rw hdi, regionsOwnW_split_elem W ro hsi, hsplitPre]
    rw [W.sepConj_assoc, W.sepConj_assoc, W.sepConj_left_comm (W.ptsTo src _ _),
        W.sepConj_left_comm (W.ptsTo dst _ _)]
    refine W.pure_sepConj_elim_left fun hr0 => ?_
    rw [W.sepConj_left_comm (W.ptsTo src _ _) Rrw,
        ← W.sepConj_assoc (W.ptsTo dst .full srcBs) Rrw,
        ← W.sepConj_assoc (W.ptsTo src _ _) Rro]
    refine W.entails_trans (W.sepConj_mono hrw2 (W.sepConj_mono_left _ hro2)) ?_
    exact W.sepConj_mono_right _ (W.sepConj_mono_right _
      (W.sepConj_mono_right Frame0 (W.pure_sepConj_intro_left (by rw [hr0]) W.entails_refl)))
  · intro rv _ _
    exact MProgOkW.pure_left fun heq => by subst heq; exact hk

/-- Borrow an arbitrary-length initialized slice from `rw[i]` as `W.ptsTo addr .full bs` for any
    read-only callee over `W : VDecWorld`, restoring `rw` unchanged. -/
theorem MProgOkW.call_rw_slice_borrow {W : VDecWorld} {callees : CalleeEnvW W} {ro : List SepRegion}
    {tailPost : List Val → W.Prop_} {α : Type}
    {sym : SymId} {args : List Val} {rc : Nat} {k : List Val → MProg α}
    {rw : List RWRegion} {i : Nat} (hi : i < rw.length)
    {addr : BitVec 64} {len : Nat} {bs : List (BitVec 8)}
    {P : W.Prop_} {Q : α → List RWRegion → W.Prop_}
    {spec : IRCallSpecW W} {PSub PKeep : W.Prop_} {POut : List Val → W.Prop_}
    (hbnd : (addr - rw[i].1).toNat + len ≤ rw[i].2.length)
    (hopt : readOptBytes (readOptSlice rw[i].2 (addr - rw[i].1).toNat len) = some bs)
    (hcall : callees.hasCall sym spec)
    (hpreP : W.Entails P (W.sepConj PSub PKeep))
    (hpre : bs.length = len → addr.toNat + len ≤ 2 ^ 64 →
      W.Entails (W.sepConj (W.ptsTo addr .full bs) PSub) (W.bupd (spec.pre args)))
    (hpost : ∀ rv : List Val, WellTypedRetVals rc rv →
      W.Entails (spec.post args rv) (W.bupd (W.sepConj (W.ptsTo addr .full bs) (POut rv))))
    (hk : ∀ rv : List Val, WellTypedRetVals rc rv →
      MProgOkW W callees ro tailPost (k rv) rw (W.sepConj (POut rv) PKeep) Q) :
    MProgOkW W callees ro tailPost (.call sym args rc k) rw P Q := by
  rcases rwBytesOwnW_focus_single_read_va W hbnd hopt with ⟨Rrw, hlen, hrw1, hrw2, hva⟩
  let Frame := W.sepConj (rwRegionsOwnW W (rw.take i))
    (W.sepConj (rwRegionsOwnW W (rw.drop (i + 1))) (W.sepConj (regionsOwnW W ro) PKeep))
  have hsplit : ∀ (A B : W.Prop_),
      W.sepConj
        (W.sepConj (rwRegionsOwnW W (rw.take i)) (W.sepConj A (rwRegionsOwnW W (rw.drop (i + 1)))))
        (W.sepConj (regionsOwnW W ro) (W.sepConj B PKeep)) =
      W.sepConj (W.sepConj A B) Frame := by
    intro A B
    dsimp only [Frame]
    rw [W.sepConj_left_comm (rwRegionsOwnW W (rw.take i)) A,
        W.sepConj_assoc,
        W.sepConj_left_comm (regionsOwnW W ro) B,
        W.sepConj_assoc (rwRegionsOwnW W (rw.take i)),
        W.sepConj_left_comm (rwRegionsOwnW W (rw.drop (i + 1))) B,
        W.sepConj_left_comm (rwRegionsOwnW W (rw.take i)) B,
        ← W.sepConj_assoc A B]
  refine MProgOkW.call hcall (R := W.sepConj Rrw Frame)
    (rwOf := fun _ => rw) (pOf := fun rv => W.sepConj (POut rv) PKeep) ?_ ?_ ?_
  · refine W.entails_trans (W.sepConj_mono_right _ (W.sepConj_mono_right _ hpreP)) ?_
    rw [rwRegionsOwnW_split_elem W rw hi, hsplit]
    refine W.entails_trans (W.sepConj_mono_left _ (W.sepConj_mono_left _ (W.assert_pure_left hva))) ?_
    rw [W.sepConj_assoc, W.sepConj_assoc]
    refine W.pure_sepConj_elim_left fun hva' => ?_
    refine W.entails_trans (W.sepConj_mono_left _ hrw1) ?_
    rw [W.sepConj_assoc, W.sepConj_left_comm Rrw PSub, ← W.sepConj_assoc (W.ptsTo addr .full bs)]
    exact W.entails_trans (W.sepConj_mono_left _ (hpre hlen hva')) (W.bupd_frame_r _ _)
  · intro rv hrlen hall
    refine W.entails_trans (W.sepConj_mono_left _ (hpost rv ⟨hrlen, hall⟩)) ?_
    refine W.entails_trans (W.bupd_frame_r _ _) (W.bupd_mono ?_)
    rw [rwRegionsOwnW_split_elem W rw hi, hsplit]
    rw [W.sepConj_assoc (W.ptsTo addr .full bs),
        W.sepConj_left_comm (POut rv) Rrw,
        ← W.sepConj_assoc (W.ptsTo addr .full bs) Rrw,
        ← W.sepConj_assoc (W.sepConj (W.ptsTo addr .full bs) Rrw) (POut rv)]
    exact W.sepConj_mono_left Frame (W.sepConj_mono_left (POut rv) hrw2)
  · intro rv hrlen hall
    exact hk rv ⟨hrlen, hall⟩

end VDec.Transfer
