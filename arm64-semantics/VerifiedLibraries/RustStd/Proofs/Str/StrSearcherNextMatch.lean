/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Pure.TwoWayNextMatchPure
public import VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNextMatchLoop

/-!
# Crate-Emitted `<StrSearcher as Searcher>::next_match` Template (`VerifiedLibraries.RustStd.Proofs.Str.StrSearcherNextMatch`)

Verifies the canonical 221-instruction (`884 B`) crate-emitted AArch64 monomorphization of
`<core::str::pattern::StrSearcher as Searcher>::next_match` (zero live callees) for any
`CodeAtom` satisfying `StrSearcherNextMatchAtomOk`:

1. **`str_searcher_next_match_atom_ok`**: general non-empty `needleBs` contract
   (`strSearcherNextMatchSpec`) over `Pure.TwoWayValid` and `Pure.findSubstr?`;
2. **`str_searcher_next_match_from_one_atom_ok`**: deterministic multi-call 1-byte needle `[c]`
   contract (`strSearcherNextMatchFromOneSpec`) from arbitrary `pos ≤ hayBs.length` over
   `Pure.findSubstrFrom`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Non-Periodic Two-Way Loops (`+0x168..+0x1dc`) & General Non-Empty Needle Entry -/

section NonPerLoops

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {rb0 : MachineRegs} {outPtr searcherPtr hayPtr : BitVec 64} {dqHay : Dfrac}
  {hayBs : List (BitVec 8)} {needlePtr : BitVec 64} {dqNeedle : Dfrac}
  {needleBs : List (BitVec 8)} {st : Pure.StrSearcherState}

private theorem nonper_left_loop_1b4
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid needleBs st) (his_nonper : st.isPeriodic = false)
    (hhay_lt : hayBs.length < 2 ^ 62) (_hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (_hndl_bnd : needlePtr.toNat + needleBs.length < 2 ^ 64) (hsp0 : rb0.sp.toNat % 16 = 0)
    {pos : Nat}
    (hpos_le : pos + needleBs.length ≤ hayBs.length)
    (hright_eq : ∀ r (_hr1 : st.critPos ≤ r) (hr2 : r < needleBs.length),
      hayBs[pos + r]'(by omega) = needleBs[r]'hr2)
    (hfind_eq : Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos)
    (hcont_next : ∀ (pf' mf' : BitVec 64) (rbNext : MachineRegs),
      pos + st.period + needleBs.length ≤ hayBs.length →
      Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs (pos + st.period) →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rbNext →
      rbNext.x2 = BitVec.ofNat 64 (needleBs.length - st.critPos) →
      rbNext.x9 = BitVec.ofNat 64 (pos + st.period + (needleBs.length - 1)) →
      rbNext.x14 = BitVec.ofNat 64 (pos + st.period) →
      rbNext.x18 = BitVec.ofNat 64 st.critPos - 1#64 →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x168#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf' mf' rbNext)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st))) :
    ∀ (j : Nat) (pf mf : BitVec 64) (rb : MachineRegs),
      j ≤ st.critPos →
      (∀ r (_hr1 : j ≤ r) (_hr2 : r < st.critPos),
        hayBs[pos + r]'(by have := htw.hcrit_lt; omega) = needleBs[r]'(by have := htw.hcrit_lt; omega)) →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rb →
      rb.x2 = BitVec.ofNat 64 (needleBs.length - st.critPos) →
      rb.x3 = hayPtr + BitVec.ofNat 64 pos →
      rb.x9 = BitVec.ofNat 64 j - 1#64 →
      rb.x14 = BitVec.ofNat 64 pos →
      rb.x18 = BitVec.ofNat 64 st.critPos - 1#64 →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x1b4#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  intro j
  have hne := htw.hne; have hcrit_lt := htw.hcrit_lt
  obtain ⟨hper_eq, hnonper_shift⟩ := htw.hnonperiodic_props his_nonper
  have hper_le : st.period ≤ needleBs.length + 1 := by
    rw [hper_eq]
    have : Nat.max (needleBs.length - st.critPos) st.critPos < needleBs.length + 1 :=
      Nat.max_lt.mpr ⟨by omega, by omega⟩
    omega
  induction j with
  | zero =>
    intro pf mf rb _ hleft hb _ _ hx9 hx14 _
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    have hmatch_all : AtomSep.Pure.readSlice hayBs pos needleBs.length = needleBs :=
      (Pure.readSlice_eq_self_iff hpos_le).mpr fun k hk =>
        if hkc : k < st.critPos then hleft k (Nat.zero_le _) hkc else hright_eq k (by omega) hk
    dsimp only [nextMatchPre]
    norm_regs; conv => arg 3; simp only [hb.hx0, hb.hx1, hb.hx8, hx9, hx14, hb.sp_rb]
    sym_steps to 0x200
    sym_generalize_regs rbSome keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
      x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x1, x8, x14]
    exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
      (next_match_epilogue_some_200 hret_addr hsp0
        (hfind_eq.trans (Pure.findSubstrFrom_of_match hpos_le hmatch_all))
        pf mf rbSome ‹rbSome.sp = _›
        (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
        ‹rbSome.x0 = _› ‹rbSome.x1 = _› ‹rbSome.x14 = _› ‹rbSome.x8 = _›)
  | succ j ih =>
    intro pf mf rb hj_le hleft hb hx2 hx3 hx9 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    have hx18_eq : BitVec.ofNat 64 st.critPos - 1#64 = BitVec.ofNat 64 (st.critPos - 1) :=
      strSearcher_bv64_ofNat_sub (by omega) (by omega)
    dsimp only [nextMatchPre]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hb.hx8, hx9, hb.hx10, hb.hx11,
      hb.hx12, hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    rw [strSearcher_bv64_sub_one (by omega), hx18_eq]
    sym_steps to 0x1b8
    sym_branch heq_neg1
    · exfalso
      have hz : BitVec.ofNat 64 (j + 1) = 0#64 := by
        rw [← strSearcher_bv64_ofNat_add j 1]; have := beq_iff_eq.mp heq_neg1; bv_omega
      have := (strSearcher_bv64_eq_iff (by omega) (by decide)).mp hz; omega
    · sym_steps to 0x1c0
      sym_branch hpanic
      · exfalso
        have := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hpanic); omega
      · ptsTo_focus needlePtr j 1
        sep_rw [show ptsTo (needlePtr + BitVec.ofNat 64 j) dqNeedle (AtomSep.Pure.readSlice needleBs j 1) =
            ptsTo (needlePtr + BitVec.ofNat 64 j) dqNeedle [needleBs[j]] by
          rw [strSearcher_readSlice_one (by omega)]]
        ptsTo_focus hayPtr (pos + j) 1
        sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 (pos + j)) dqHay (AtomSep.Pure.readSlice hayBs (pos + j) 1) =
            ptsTo (hayPtr + BitVec.ofNat 64 (pos + j)) dqHay [hayBs[pos + j]] by
          rw [strSearcher_readSlice_one (by omega)]]
        sym_steps to 0x1d4
        ptsTo_unfocus hayPtr
        sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs (pos + j) [hayBs[pos + j]]) =
            ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
        ptsTo_unfocus needlePtr
        sep_rw [show ptsTo needlePtr dqNeedle (AtomSep.Pure.writeSlice needleBs j [needleBs[j]]) =
            ptsTo needlePtr dqNeedle needleBs by rw [strSearcher_writeSlice_one]]
        sym_branch heq_b
        · have hb_eq := (strSearcher_bv8_eq_of_zext_beq (by decide) heq_b).symm
          sym_generalize_regs rbRec keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
            x0, x1, x2, x3, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
          exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
            (ih pf mf rbRec (by omega)
              (fun r _ hr2 => if hrj : r = j then hrj ▸ hb_eq else hleft r (by omega) hr2)
              (hb.step ‹rbRec.sp = _› (by constructor <;> simp [*])
                ‹rbRec.x0 = _› ‹rbRec.x1 = _› ‹rbRec.x8 = _› ‹rbRec.x10 = _› ‹rbRec.x11 = _›
                ‹rbRec.x12 = _› ‹rbRec.x13 = _› ‹rbRec.x15 = _› ‹rbRec.x16 = _› ‹rbRec.x17 = _›)
              ‹rbRec.x2 = _› ‹rbRec.x3 = _› ‹rbRec.x9 = _› ‹rbRec.x14 = _›
              (by rw [‹rbRec.x18 = _›, ← hx18_eq]))
        · have hb_ne : hayBs[pos + j] ≠ needleBs[j] := fun he => by rw [he] at heq_b; simp at heq_b
          have hne_pos : AtomSep.Pure.readSlice hayBs pos needleBs.length ≠ needleBs := fun hm =>
            hb_ne (((Pure.readSlice_eq_self_iff hpos_le).mp hm) j (by omega))
          have hfind_next : Pure.findSubstr? hayBs needleBs =
              Pure.findSubstrFrom hayBs needleBs (pos + st.period) := by
            rw [hfind_eq, Pure.findSubstrFrom_skip (by omega)
              (hnonper_shift hayBs pos hpos_le hright_eq hne_pos)]
          sym_steps to 0x164
          simp only [strSearcher_bv64_ofNat_add pos st.period,
            strSearcher_bv64_add3 pos st.period (needleBs.length - 1)]
          sym_branch hdone
          · have hge_end := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hdone)
            sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
              x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
            exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
              (next_match_epilogue_none_1e0 hret_addr hsp0
                (hfind_next.trans (Pure.findSubstrFrom_of_gt (by omega)))
                pf mf rbEnd ‹rbEnd.sp = _›
                (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
                ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
          · have hnle := of_decide_eq_false hdone
            rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
            sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
              x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
              x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
            exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
              (hcont_next pf mf rbNext (by omega) hfind_next
                (hb.step ‹rbNext.sp = _› (by constructor <;> simp [*])
                  ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x8 = _› ‹rbNext.x10 = _› ‹rbNext.x11 = _›
                  ‹rbNext.x12 = _› ‹rbNext.x13 = _› ‹rbNext.x15 = _› ‹rbNext.x16 = _› ‹rbNext.x17 = _›)
                ‹rbNext.x2 = _› ‹rbNext.x9 = _› ‹rbNext.x14 = _› (by rw [‹rbNext.x18 = _›, ← hx18_eq]))

private theorem neg_bv_sub_one (x : BitVec 64) : (0#64 - x) - 1#64 = 0#64 - (x + 1#64) := by bv_omega
private theorem neg_neg_bv_sub_one (x : BitVec 64) : 0#64 - ((0#64 - x) - 1#64) = x + 1#64 := by bv_omega

private theorem nonper_right_loop_184
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid needleBs st) (his_nonper : st.isPeriodic = false)
    (hhay_lt : hayBs.length < 2 ^ 62) (hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (hndl_bnd : needlePtr.toNat + needleBs.length < 2 ^ 64) (hsp0 : rb0.sp.toNat % 16 = 0)
    {pos : Nat}
    (hpos_le : pos + needleBs.length ≤ hayBs.length)
    (hfind_eq : Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos)
    (hcont_next : ∀ (pos' : Nat) (pf' mf' : BitVec 64) (rbNext : MachineRegs),
      pos < pos' → pos' + needleBs.length ≤ hayBs.length →
      Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos' →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rbNext →
      rbNext.x2 = BitVec.ofNat 64 (needleBs.length - st.critPos) →
      rbNext.x9 = BitVec.ofNat 64 (pos' + (needleBs.length - 1)) →
      rbNext.x14 = BitVec.ofNat 64 pos' →
      rbNext.x18 = BitVec.ofNat 64 st.critPos - 1#64 →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x168#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf' mf' rbNext)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st))) :
    ∀ (rem k : Nat) (pf mf : BitVec 64) (rb : MachineRegs),
      st.critPos ≤ k → (_hsum : k + rem = needleBs.length) →
      (∀ r (_hr1 : st.critPos ≤ r) (_hr2 : r < k),
        hayBs[pos + r]'(by omega) = needleBs[r]'(by omega)) →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rb →
      rb.x2 = BitVec.ofNat 64 (needleBs.length - st.critPos) →
      rb.x3 = BitVec.ofNat 64 (pos + k) →
      rb.x4 = BitVec.ofNat 64 rem →
      rb.x5 = needlePtr + BitVec.ofNat 64 k →
      rb.x9 = 0#64 - BitVec.ofNat 64 (pos + (k - st.critPos)) →
      rb.x14 = BitVec.ofNat 64 pos →
      rb.x18 = BitVec.ofNat 64 st.critPos - 1#64 →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x184#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  intro rem
  have hne := htw.hne; have hcrit_lt := htw.hcrit_lt
  obtain ⟨hper_eq, _⟩ := htw.hnonperiodic_props his_nonper
  induction rem with
  | zero =>
    intro k pf mf rb _ hsum hright hb hx2 hx3 hx4 hx5 hx9 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    have hk_eq : k = needleBs.length := by omega
    subst hk_eq
    dsimp only [nextMatchPre]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hx4, hx5, hb.hx8, hx9, hb.hx10,
      hb.hx11, hb.hx12, hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    sym_steps to 0x1b4
    sym_generalize_regs rbLeft keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
      x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
      x0, x1, x2, x3, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
    exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
      (nonper_left_loop_1b4 hret_addr htw his_nonper hhay_lt hhay_bnd hndl_bnd hsp0 hpos_le
        hright hfind_eq
        (fun pf' mf' rbNext hpos' hfind' hbN =>
          hcont_next (pos + st.period) pf' mf' rbNext (by have := htw.hper_pos; omega) hpos' hfind' hbN)
        st.critPos pf mf rbLeft (Nat.le_refl _) (fun _ _ _ => by omega)
        (hb.step ‹rbLeft.sp = _› (by constructor <;> simp [*])
          ‹rbLeft.x0 = _› ‹rbLeft.x1 = _› ‹rbLeft.x8 = _› ‹rbLeft.x10 = _› ‹rbLeft.x11 = _›
          ‹rbLeft.x12 = _› ‹rbLeft.x13 = _› ‹rbLeft.x15 = _› ‹rbLeft.x16 = _› ‹rbLeft.x17 = _›)
        ‹rbLeft.x2 = _› ‹rbLeft.x3 = _› ‹rbLeft.x9 = _› ‹rbLeft.x14 = _› ‹rbLeft.x18 = _›)
  | succ rem ih =>
    intro k pf mf rb hk_ge hsum hright hb hx2 hx3 hx4 hx5 hx9 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    have hne0 : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := fun he => by
      have := (strSearcher_bv64_eq_iff (by omega) (by decide)).mp he; omega
    dsimp only [nextMatchPre]
    ptsTo_focus needlePtr k 1
    sep_rw [show ptsTo (needlePtr + BitVec.ofNat 64 k) dqNeedle (AtomSep.Pure.readSlice needleBs k 1) =
        ptsTo (needlePtr + BitVec.ofNat 64 k) dqNeedle [needleBs[k]] by
      rw [strSearcher_readSlice_one (by omega)]]
    ptsTo_focus hayPtr (pos + k) 1
    sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 (pos + k)) dqHay (AtomSep.Pure.readSlice hayBs (pos + k) 1) =
        ptsTo (hayPtr + BitVec.ofNat 64 (pos + k)) dqHay [hayBs[pos + k]] by
      rw [strSearcher_readSlice_one (by omega)]]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hx3, hx4, hx5, hb.hx8, hx9, hb.hx10,
      hb.hx11, hb.hx12, hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    sym_branch hz4
    · exact absurd (beq_iff_eq.mp hz4) hne0
    · sym_steps to 0x1a0
      ptsTo_unfocus hayPtr
      sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs (pos + k) [hayBs[pos + k]]) =
          ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
      ptsTo_unfocus needlePtr
      sep_rw [show ptsTo needlePtr dqNeedle (AtomSep.Pure.writeSlice needleBs k [needleBs[k]]) =
          ptsTo needlePtr dqNeedle needleBs by rw [strSearcher_writeSlice_one]]
      sym_branch heq_b
      · have hb_eq := (strSearcher_bv8_eq_of_zext_beq (by decide) heq_b).symm
        sym_generalize_regs rbRec keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
          x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
          x0, x1, x2, x3, x4, x5, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
        exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
          (ih (k + 1) pf mf rbRec (by omega) (by omega)
            (fun r hr1 _ => by
              by_cases hrk : r = k
              · subst hrk; exact hb_eq
              · exact hright r hr1 (by omega))
            (hb.step ‹rbRec.sp = _› (by constructor <;> simp [*])
              ‹rbRec.x0 = _› ‹rbRec.x1 = _› ‹rbRec.x8 = _› ‹rbRec.x10 = _› ‹rbRec.x11 = _›
              ‹rbRec.x12 = _› ‹rbRec.x13 = _› ‹rbRec.x15 = _› ‹rbRec.x16 = _› ‹rbRec.x17 = _›)
            ‹rbRec.x2 = _›
            (by rw [‹rbRec.x3 = _›, strSearcher_bv64_ofNat_add (pos + k) 1,
              show pos + k + 1 = pos + (k + 1) by omega])
            (by rw [‹rbRec.x4 = _›, strSearcher_bv64_ofNat_sub (by omega) (by omega)]; simp)
            ‹rbRec.x5 = _›
            (by rw [‹rbRec.x9 = _›, neg_bv_sub_one, strSearcher_bv64_ofNat_add _ 1,
              show pos + (k - st.critPos) + 1 = pos + (k + 1 - st.critPos) by omega])
            ‹rbRec.x14 = _› ‹rbRec.x18 = _›)
      · have hb_ne : hayBs[pos + k] ≠ needleBs[k] := fun he => by rw [he] at heq_b; simp at heq_b
        let pos' := pos + (k - st.critPos) + 1
        have hfind_next : Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos' := by
          rw [hfind_eq, Pure.findSubstrFrom_skip (by omega)
            (htw.hshift_right hayBs pos k hpos_le hk_ge (by omega) hright hb_ne)]
        have hx14_p : 0#64 - ((0#64 - BitVec.ofNat 64 (pos + (k - st.critPos))) - 1#64) =
            BitVec.ofNat 64 pos' := by rw [neg_neg_bv_sub_one, strSearcher_bv64_ofNat_add]
        sym_steps to 0x164
        simp only [hx14_p, strSearcher_bv64_ofNat_add pos' (needleBs.length - 1)]
        sym_branch hdone
        · have hge_end := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hdone)
          sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
          exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
            (next_match_epilogue_none_1e0 hret_addr hsp0
              (hfind_next.trans (Pure.findSubstrFrom_of_gt (by omega)))
              pf mf rbEnd ‹rbEnd.sp = _›
              (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
              ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
        · have hnle := of_decide_eq_false hdone
          rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
          sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
            x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
            x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
          exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
            (hcont_next pos' pf mf rbNext (by omega) (by omega) hfind_next
              (hb.step ‹rbNext.sp = _› (by constructor <;> simp [*])
                ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x8 = _› ‹rbNext.x10 = _› ‹rbNext.x11 = _›
                ‹rbNext.x12 = _› ‹rbNext.x13 = _› ‹rbNext.x15 = _› ‹rbNext.x16 = _› ‹rbNext.x17 = _›)
              ‹rbNext.x2 = _› ‹rbNext.x9 = _› ‹rbNext.x14 = _› ‹rbNext.x18 = _›)

private theorem nonper_outer_loop_168
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid needleBs st) (his_nonper : st.isPeriodic = false)
    (hhay_lt : hayBs.length < 2 ^ 62) (hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (hndl_bnd : needlePtr.toNat + needleBs.length < 2 ^ 64) (hsp0 : rb0.sp.toNat % 16 = 0) :
    ∀ (fuel pos : Nat) (pf mf : BitVec 64) (rb : MachineRegs),
      hayBs.length - pos ≤ fuel →
      pos + needleBs.length ≤ hayBs.length →
      Pure.findSubstr? hayBs needleBs = Pure.findSubstrFrom hayBs needleBs pos →
      NextMatchBase (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
        (hayPtr := hayPtr) (hayBs := hayBs) (needlePtr := needlePtr) (needleBs := needleBs)
        (st := st) rb →
      rb.x2 = BitVec.ofNat 64 (needleBs.length - st.critPos) →
      rb.x9 = BitVec.ofNat 64 (pos + (needleBs.length - 1)) →
      rb.x14 = BitVec.ofNat 64 pos →
      rb.x18 = BitVec.ofNat 64 st.critPos - 1#64 →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x168#64)
        (nextMatchPre (pl := pl) (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st) pf mf rb)
        (nextMatchPost (rb0 := rb0) (outPtr := outPtr) (searcherPtr := searcherPtr)
          (hayPtr := hayPtr) (dqHay := dqHay) (hayBs := hayBs) (needlePtr := needlePtr)
          (dqNeedle := dqNeedle) (needleBs := needleBs) (st := st)) := by
  intro fuel
  have hne := htw.hne; have hcrit_lt := htw.hcrit_lt
  induction fuel with
  | zero => intro _ _ _ _ _ _; omega
  | succ fuel ih =>
    intro pos pf mf rb hfuel hpos_le hfind_eq hb hx2 hx9 hx14 hx18
    have hsp_al := strSearcher_spAligned_sub16 hsp0 hb.sp_rb
    let endOff := pos + (needleBs.length - 1)
    dsimp only [nextMatchPre]
    ptsTo_focus hayPtr endOff 1
    sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 endOff) dqHay (AtomSep.Pure.readSlice hayBs endOff 1) =
        ptsTo (hayPtr + BitVec.ofNat 64 endOff) dqHay [hayBs[endOff]] by
      rw [strSearcher_readSlice_one (by omega)]]
    norm_regs
    conv => arg 3; simp only [hb.hx0, hb.hx1, hx2, hb.hx8, hx9, hb.hx10, hb.hx11, hb.hx12,
      hb.hx13, hx14, hb.hx15, hb.hx16, hb.hx17, hx18, hb.sp_rb]
    sym_steps to 0x170
    ptsTo_unfocus hayPtr
    sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs endOff [hayBs[endOff]]) =
        ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
    sym_branch hbset
    · have hbit_false : st.byteset.getLsbD (hayBs[endOff].toNat % 64) = false := by
        rw [Bool.not_eq_true', strSearcher_lsr64_bit0] at hbset; exact hbset
      have hfind_next : Pure.findSubstr? hayBs needleBs =
          Pure.findSubstrFrom hayBs needleBs (pos + needleBs.length) := by
        rw [hfind_eq, Pure.findSubstrFrom_skip_byteset htw hpos_le hbit_false]
      dsimp only [StrSearcherOwn]
      sym_steps to 0x164
      simp only [strSearcher_bv64_ofNat_add pos needleBs.length,
        strSearcher_bv64_add3 pos needleBs.length (needleBs.length - 1)]
      sym_branch hdone
      · have hge_end := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true hdone)
        sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
          x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
        exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
          (next_match_epilogue_none_1e0 hret_addr hsp0
            (hfind_next.trans (Pure.findSubstrFrom_of_gt (by omega)))
            (BitVec.ofNat 64 (pos + needleBs.length)) mf rbEnd ‹rbEnd.sp = _›
            (CalleeSavedPreserved.trans hb.cs (by constructor <;> simp [*]))
            ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
      · have hnle := of_decide_eq_false hdone
        rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
        sym_generalize_regs rbNext keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
          x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
          x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
        exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
          (ih (pos + needleBs.length) (BitVec.ofNat 64 (pos + needleBs.length)) mf rbNext
            (by omega) (by omega) hfind_next
            (hb.step ‹rbNext.sp = _› (by constructor <;> simp [*])
              ‹rbNext.x0 = _› ‹rbNext.x1 = _› ‹rbNext.x8 = _› ‹rbNext.x10 = _› ‹rbNext.x11 = _›
              ‹rbNext.x12 = _› ‹rbNext.x13 = _› ‹rbNext.x15 = _› ‹rbNext.x16 = _› ‹rbNext.x17 = _›)
            ‹rbNext.x2 = _› ‹rbNext.x9 = _› ‹rbNext.x14 = _› ‹rbNext.x18 = _›)
    · sym_steps to 0x184
      sym_generalize_regs rbRight keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
        x0, x1, x2, x3, x4, x5, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (nonper_right_loop_184 hret_addr htw his_nonper hhay_lt hhay_bnd hndl_bnd hsp0 hpos_le
          hfind_eq
          (fun pos' pf' mf' rbNext _ hpos' hfind' hbN =>
            ih pos' pf' mf' rbNext (by omega) hpos' hfind' hbN)
          (needleBs.length - st.critPos) st.critPos pf mf rbRight (Nat.le_refl _) (by omega)
          (fun _ _ _ => by omega)
          (hb.step ‹rbRight.sp = _› (by constructor <;> simp [*])
            ‹rbRight.x0 = _› ‹rbRight.x1 = _› ‹rbRight.x8 = _› ‹rbRight.x10 = _› ‹rbRight.x11 = _›
            ‹rbRight.x12 = _› ‹rbRight.x13 = _› ‹rbRight.x15 = _› ‹rbRight.x16 = _› ‹rbRight.x17 = _›)
          ‹rbRight.x2 = _›
          (by rw [‹rbRight.x3 = _›, Nat.add_comm, strSearcher_bv64_ofNat_add])
          ‹rbRight.x4 = _› ‹rbRight.x5 = _›
          (by rw [‹rbRight.x9 = _›, Nat.sub_self, Nat.add_zero])
          ‹rbRight.x14 = _› ‹rbRight.x18 = _›)

end NonPerLoops

private theorem str_searcher_next_match_canon_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (outPtr searcherPtr hayPtr : BitVec 64) (dqHay : Dfrac) (hayBs : List (BitVec 8))
    (needlePtr : BitVec 64) (dqNeedle : Dfrac) (needleBs : List (BitVec 8))
    (st : Pure.StrSearcherState) :
    AbiCallOk onExit (pl.atomAddr strSearcherCanonMainAtom.id)
      (CodeAtomLoaded strSearcherCanonMainAtom pl ∗ CodeAtomLoaded strSearcherCanonRetAtom pl)
      (strSearcherNextMatchSpec outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle needleBs st) := by
  sym_open_inv as ⟨htw, hhay_lt, hndl_lt, hhay_bnd, hndl_bnd, hout_bnd, hout_al,
    hsearch_bnd, hsearch_al, hx0, hx8⟩
  have hsp_al := AtomSep.spAligned_of_mod16 hsp
  have hne := htw.hne; have hcrit_lt := htw.hcrit_lt
  sym_stack_alloc 16
  dsimp only [StrSearcherOwn]
  norm_regs; conv => arg 3; simp only [hx0, hx8]
  sym_steps to 0x024
  rw [strSearcher_bv64_ofNat_sub hne (by omega)]
  cases his_per : st.isPeriodic
  · simp only [Bool.false_eq_true, ↓reduceIte]
    sym_steps to 0x138
    sym_branch htoo_short
    · have hge := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true htoo_short)
      sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (next_match_epilogue_none_1e0 hret_addr hsp (Pure.findSubstrFrom_of_gt (by omega))
          0#64 0xffffffffffffffff#64 rbEnd ‹rbEnd.sp = _›
          (by constructor <;> simp [*]) ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
    · have hnle := of_decide_eq_false htoo_short
      rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
      sym_steps to 0x168
      have hcsel_rem :
          (if decide (BitVec.ofNat 64 needleBs.length < BitVec.ofNat 64 st.critPos) = true then 0#64
           else BitVec.ofNat 64 needleBs.length - BitVec.ofNat 64 st.critPos) =
          BitVec.ofNat 64 (needleBs.length - st.critPos) := by
        simp only [decide_eq_false (show ¬ (BitVec.ofNat 64 needleBs.length < BitVec.ofNat 64 st.critPos) by
          rw [strSearcher_bv64_ult_iff (by omega) (by omega)]; omega), Bool.false_eq_true, ↓reduceIte]
        exact strSearcher_bv64_ofNat_sub (by omega) (by omega)
      sym_generalize_regs rbInit keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
        x0, x1, x2, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (nonper_outer_loop_168 hret_addr htw his_per hhay_lt hhay_bnd hndl_bnd hsp hayBs.length 0
          0#64 0xffffffffffffffff#64 rbInit (by omega) (by omega) rfl
          ⟨‹rbInit.sp = _›, by constructor <;> simp [*],
           ‹rbInit.x0 = _›, ‹rbInit.x1 = _›, ‹rbInit.x8 = _›, ‹rbInit.x10 = _›, ‹rbInit.x11 = _›,
           ‹rbInit.x12 = _›, ‹rbInit.x13 = _›, ‹rbInit.x15 = _›, ‹rbInit.x16 = _›, ‹rbInit.x17 = _›⟩
          (by rw [‹rbInit.x2 = _›]; exact hcsel_rem)
          (by simpa using ‹rbInit.x9 = _›) ‹rbInit.x14 = _› ‹rbInit.x18 = _›)
  · simp only [↓reduceIte]
    sym_steps to 0x034
    sym_branch htoo_short
    · have hge := (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (of_decide_eq_true htoo_short)
      sym_generalize_regs rbEnd keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30, x0, x8]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (next_match_epilogue_none_1e0 hret_addr hsp (Pure.findSubstrFrom_of_gt (by omega))
          0#64 0#64 rbEnd ‹rbEnd.sp = _›
          (by constructor <;> simp [*]) ‹rbEnd.x0 = _› ‹rbEnd.x8 = _›)
    · have hnle := of_decide_eq_false htoo_short
      rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnle
      sym_steps to 0x078
      sym_generalize_regs rbInit keeping [sp, x19, x20, x21, x22, x23, x24, x25, x26, x27,
        x28, x29, v8, v9, v10, v11, v12, v13, v14, v15, x30,
        x0, x1, x2, x3, x8, x10, x11, x12, x13, x14, x15, x16, x17, x18]
      exact Reaches.mono_pre (by dsimp only [nextMatchPre, StrSearcherOwn]; sep_perm)
        (per_outer_loop_078 hret_addr htw his_per hhay_lt hhay_bnd hndl_bnd hsp hayBs.length 0 0
          0#64 0#64 rbInit (by omega) (by omega) (by omega) (fun _ _ => by omega) rfl
          ⟨‹rbInit.sp = _›, by constructor <;> simp [*],
           ‹rbInit.x0 = _›, ‹rbInit.x1 = _›, ‹rbInit.x8 = _›, ‹rbInit.x10 = _›, ‹rbInit.x11 = _›,
           ‹rbInit.x12 = _›, ‹rbInit.x13 = _›, ‹rbInit.x15 = _›, ‹rbInit.x16 = _›, ‹rbInit.x17 = _›⟩
          ‹rbInit.x2 = _› (by simpa using ‹rbInit.x3 = _›) ‹rbInit.x14 = _› ‹rbInit.x18 = _›)

/-- Placement-polymorphic template theorem for ANY crate's 221-instruction (`884 B`)
    `<core::str::pattern::StrSearcher as Searcher>::next_match` atom matching
    `StrSearcherNextMatchAtomOk`, on any non-empty `needleBs`. -/
theorem str_searcher_next_match_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (atom : CodeAtom) (hok : StrSearcherNextMatchAtomOk atom)
    (outPtr searcherPtr hayPtr : BitVec 64) (dqHay : Dfrac) (hayBs : List (BitVec 8))
    (needlePtr : BitVec 64) (dqNeedle : Dfrac) (needleBs : List (BitVec 8))
    (st : Pure.StrSearcherState) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strSearcherNextMatchSpec outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle needleBs st) := by
  let pl' := strSearcherTplPlacement pl atom.id
  have hmain_addr : pl'.atomAddr strSearcherCanonMainAtom.id = pl.atomAddr atom.id := by
    simp [pl', strSearcherTplPlacement, strSearcherCanonMainAtom]
  have hret_addr : pl'.atomAddr strSearcherCanonRetAtom.id =
      pl'.atomAddr strSearcherCanonMainAtom.id + 0x34c#64 := by
    simp [pl', strSearcherTplPlacement, strSearcherCanonMainAtom, strSearcherCanonRetAtom,
      strSearcherCanonMainAtomId, strSearcherCanonRetAtomId]
  rw [← hmain_addr]
  exact AbiCallOk.mono_ctx (strSearcher_canon_entails hok)
    (str_searcher_next_match_canon_ok onExit pl' hret_addr
      outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle needleBs st)

/-! ## 2. Deterministic Multi-Call 1-Byte Needle Contract & Template Theorem -/

private theorem zext32_beq_u8_iff {a b : BitVec 8} :
    (a.zeroExtend 32 == b.zeroExtend 32) = (a == b) := by
  by_cases h : a = b
  · subst h; simp
  · have hne : a.zeroExtend 32 ≠ b.zeroExtend 32 := by
      intro he; apply h; apply BitVec.eq_of_toNat_eq
      simpa [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 32),
        Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 32)] using congrArg BitVec.toNat he
    simp [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hne]

private def StrOneRetPost (outPtr searcherPtr hayPtr : BitVec 64) (dqHay : Dfrac)
    (hayBs : List (BitVec 8)) (needlePtr : BitVec 64) (dqNeedle : Dfrac) (c : BitVec 8)
    (st : Pure.StrSearcherState) (pos : Nat) (rb0 : MachineRegs) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp 16 ∗
    (strSearcherNextMatchFromOneSpec outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos).post rb0 rb'

private def StrOneLoopState (pl : LinkPlacement) (rb0 rb : MachineRegs)
    (outPtr searcherPtr hayPtr : BitVec 64) (dqHay : Dfrac) (hayBs : List (BitVec 8))
    (needlePtr : BitVec 64) (dqNeedle : Dfrac) (c : BitVec 8)
    (st : Pure.StrSearcherState) (pf mf : BitVec 64) : SepProp :=
  CodeAtomLoaded strSearcherCanonMainAtom pl ∗ CodeAtomLoaded strSearcherCanonRetAtom pl ∗
  regsOwn rb ∗ StackBelow (rb0.sp - 16#64) 0 ∗
  ptsTo (rb0.sp - 16#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsToUninit outPtr 24 ∗
  StrSearcherOwn searcherPtr hayPtr hayBs.length needlePtr 1 st pf mf ∗
  ptsTo hayPtr dqHay hayBs ∗ ptsTo needlePtr dqNeedle [c]

private def StrOnePerRegs (rb0 rb : MachineRegs) (outPtr searcherPtr hayPtr needlePtr : BitVec 64)
    (hayLen p : Nat) (st : Pure.StrSearcherState) : Prop :=
  rb.sp = rb0.sp - 16#64 ∧ CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x29 := rb0.x29 } ∧
  rb.x0 = searcherPtr ∧ rb.x1 = 1#64 ∧ rb.x2 = BitVec.ofNat 64 p ∧ rb.x3 = BitVec.ofNat 64 p ∧
  rb.x8 = outPtr ∧ rb.x10 = BitVec.ofNat 64 hayLen ∧ rb.x11 = needlePtr ∧ rb.x12 = hayPtr ∧
  rb.x13 = 0#64 ∧ rb.x14 = 0#64 ∧ rb.x15 = 0#64 ∧ rb.x16 = st.byteset ∧ rb.x17 = 1#64 ∧ rb.x18 = 0#64

private def StrOneNonPerRegs (rb0 rb : MachineRegs) (outPtr searcherPtr hayPtr needlePtr : BitVec 64)
    (hayLen p : Nat) (st : Pure.StrSearcherState) : Prop :=
  rb.sp = rb0.sp - 16#64 ∧ CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x29 := rb0.x29 } ∧
  rb.x0 = searcherPtr ∧ rb.x1 = 1#64 ∧ rb.x2 = 1#64 ∧ rb.x8 = outPtr ∧ rb.x9 = BitVec.ofNat 64 p ∧
  rb.x10 = BitVec.ofNat 64 hayLen ∧ rb.x11 = needlePtr ∧ rb.x12 = hayPtr ∧ rb.x13 = 0#64 ∧
  rb.x14 = BitVec.ofNat 64 p ∧ rb.x15 = 0#64 ∧ rb.x16 = st.byteset ∧
  rb.x17 = BitVec.ofNat 64 st.period ∧ rb.x18 = 0xffffffffffffffff#64

private theorem next_match_one_none_1e0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 rb : MachineRegs} {outPtr searcherPtr hayPtr : BitVec 64} {dqHay : Dfrac}
    {hayBs : List (BitVec 8)} {needlePtr : BitVec 64} {dqNeedle : Dfrac}
    {c : BitVec 8} {st : Pure.StrSearcherState} {pos : Nat} {pf : BitVec 64}
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (hsp0_ge : 16 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0)
    (hnone : Pure.findSubstrFrom hayBs [c] pos = none)
    (hsp_rb : rb.sp = rb0.sp - 16#64)
    (hcs : CalleeSavedPreserved rb0 { rb with sp := rb0.sp, x29 := rb0.x29 })
    (hx0 : rb.x0 = searcherPtr) (hx8 : rb.x8 = outPtr)
    (hx10 : rb.x10 = BitVec.ofNat 64 hayBs.length) :
    let mf := if st.isPeriodic then 0#64 else 0xffffffffffffffff#64
    Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x1e0#64)
      (StrOneLoopState pl rb0 rb outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pf mf)
      (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0) := by
  unfold StrOneLoopState StrOneRetPost
  dsimp only
  have hsp_al := strSearcher_spAligned_sub16 hsp0_al hsp_rb
  stack_frame split outPtr [8, 16]; dsimp only [StrSearcherOwn]; norm_regs
  conv => arg 3; simp only [hx0, hx8, hx10, hsp_rb]
  sym_steps to 0x1e8; sym_step
  rw [← hret_addr]
  sym_steps to 0x8
  stack_frame join (rb0.sp - 16#64); sym_stack_free
  dsimp only [strSearcherNextMatchFromOneSpec, strSearcherNextMatchFromOnePost]
  rw [hnone]
  dsimp only [StrSearcherOwn]
  rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, _, _,
    hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_ret

private theorem next_match_one_per_loop_078 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {outPtr searcherPtr hayPtr : BitVec 64} {dqHay : Dfrac}
    {hayBs : List (BitVec 8)} {needlePtr : BitVec 64} {dqNeedle : Dfrac}
    {c : BitVec 8} {st : Pure.StrSearcherState} {pos : Nat}
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid [c] st) (his_per : st.isPeriodic = true)
    (hhay_lt : hayBs.length < 2 ^ 62) (_hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (hsp0_ge : 16 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0) :
    ∀ (rem p : Nat) (pf : BitVec 64) (rb : MachineRegs),
      p + (rem + 1) = hayBs.length →
      Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] p →
      StrOnePerRegs rb0 rb outPtr searcherPtr hayPtr needlePtr hayBs.length p st →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x078#64)
        (StrOneLoopState pl rb0 rb outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pf 0#64)
        (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0) := by
  have hc_bit : st.byteset.getLsbD (c.toNat % 64) = true := htw.hbyteset c (by simp)
  have hcrit0 : st.critPos = 0 := by have := htw.hcrit_lt; simp at this; exact this
  have hper1 : st.period = 1 := by
    obtain ⟨_, hcp, _, _⟩ := htw.hperiodic_props his_per
    have := htw.hper_pos; simp [hcrit0] at hcp; omega
  have hstep :
      ∀ (p : Nat) (pf : BitVec 64) (rb : MachineRegs),
        p < hayBs.length →
        Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] p →
        StrOnePerRegs rb0 rb outPtr searcherPtr hayPtr needlePtr hayBs.length p st →
        (p + 1 < hayBs.length → ∀ (pf' : BitVec 64) (rbN : MachineRegs),
          Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] (p + 1) →
          StrOnePerRegs rb0 rbN outPtr searcherPtr hayPtr needlePtr hayBs.length (p + 1) st →
          Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x078#64)
            (StrOneLoopState pl rb0 rbN outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pf' 0#64)
            (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0)) →
        Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x078#64)
          (StrOneLoopState pl rb0 rb outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pf 0#64)
          (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0) := by
    intro p pf rb hp_lt hfind hregs hcont
    rcases hregs with ⟨hsp_rb, hcs, hx0, hx1, hx2, hx3, hx8, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18⟩
    have hsp_al := strSearcher_spAligned_sub16 hsp0_al hsp_rb
    have hp1_bv : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := strSearcher_bv64_ofNat_add p 1
    have hadvance :
        ∀ (pfNext : BitVec 64) (rb074 : MachineRegs),
          AtomSep.Pure.readSlice hayBs p ([c] : List (BitVec 8)).length ≠ [c] →
          rb074.pstate = subPState (BitVec.ofNat 64 (p + 1)) (BitVec.ofNat 64 hayBs.length) →
          StrOnePerRegs rb0 rb074 outPtr searcherPtr hayPtr needlePtr hayBs.length (p + 1) st →
          Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x074#64)
            (StrOneLoopState pl rb0 rb074 outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pfNext 0#64)
            (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0) := by
      intro pfNext rb074 hb_ne hpstA hregsA
      rcases hregsA with ⟨hspA, hcsA, hx0A, hx1A, hx2A, hx3A, hx8A, hx10A, hx11A, hx12A, hx13A, hx14A, hx15A, hx16A, hx17A, hx18A⟩
      have hfind' : Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] (p + 1) := by
        rw [hfind, Pure.findSubstrFrom_of_ne (by simp; omega) hb_ne]
      have hspA_al := strSearcher_spAligned_sub16 hsp0_al hspA
      dsimp only [StrOneLoopState]
      norm_regs; conv => arg 3; simp only [hspA, hpstA, hx0A, hx1A, hx2A, hx3A, hx8A, hx10A, hx11A, hx12A, hx13A, hx14A, hx15A, hx16A, hx17A, hx18A]
      sym_branch hge
      · have hge_nat : hayBs.length ≤ p + 1 :=
          (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (by simpa [BitVec.le_def] using hge)
        have hnone : Pure.findSubstrFrom hayBs [c] pos = none := by
          rw [hfind', Pure.findSubstrFrom_of_gt (by simp; omega)]
        sym_generalize_regs rbE keeping [sp, x0, x8, x10, x19, x20, x21, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        have hep := next_match_one_none_1e0 (onExit := onExit) (pl := pl)
          (hayPtr := hayPtr) (dqHay := dqHay) (needlePtr := needlePtr) (dqNeedle := dqNeedle)
          hret_addr hsp0_ge hsp0_al hnone ‹rbE.sp = _›
          ⟨‹rbE.x19 = _›.trans hcsA.x19_eq, ‹rbE.x20 = _›.trans hcsA.x20_eq,
           ‹rbE.x21 = _›.trans hcsA.x21_eq, ‹rbE.x22 = _›.trans hcsA.x22_eq,
           ‹rbE.x23 = _›.trans hcsA.x23_eq, ‹rbE.x24 = _›.trans hcsA.x24_eq,
           ‹rbE.x25 = _›.trans hcsA.x25_eq, ‹rbE.x26 = _›.trans hcsA.x26_eq,
           ‹rbE.x27 = _›.trans hcsA.x27_eq, ‹rbE.x28 = _›.trans hcsA.x28_eq,
           rfl, rfl,
           (congrArg _ ‹rbE.simd.v8 = _›).trans hcsA.d8_eq, (congrArg _ ‹rbE.simd.v9 = _›).trans hcsA.d9_eq,
           (congrArg _ ‹rbE.simd.v10 = _›).trans hcsA.d10_eq, (congrArg _ ‹rbE.simd.v11 = _›).trans hcsA.d11_eq,
           (congrArg _ ‹rbE.simd.v12 = _›).trans hcsA.d12_eq, (congrArg _ ‹rbE.simd.v13 = _›).trans hcsA.d13_eq,
           (congrArg _ ‹rbE.simd.v14 = _›).trans hcsA.d14_eq, (congrArg _ ‹rbE.simd.v15 = _›).trans hcsA.d15_eq⟩
          ‹rbE.x0 = _› ‹rbE.x8 = _› ‹rbE.x10 = _› (st := st) (pf := pfNext)
        rw [his_per] at hep
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; sep_perm) hep
      · have hlt_next : p + 1 < hayBs.length := by
          have hnot : ¬ (BitVec.ofNat 64 hayBs.length ≤ BitVec.ofNat 64 (p + 1)) := by
            simpa [BitVec.le_def] using hge
          rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnot; omega
        sym_generalize_regs rbN keeping [sp, x0, x1, x2, x3, x8, x10, x11, x12, x13, x14,
          x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; sep_perm)
          (hcont hlt_next pfNext rbN hfind'
            ⟨‹rbN.sp = _›,
             ⟨‹rbN.x19 = _›.trans hcsA.x19_eq, ‹rbN.x20 = _›.trans hcsA.x20_eq,
              ‹rbN.x21 = _›.trans hcsA.x21_eq, ‹rbN.x22 = _›.trans hcsA.x22_eq,
              ‹rbN.x23 = _›.trans hcsA.x23_eq, ‹rbN.x24 = _›.trans hcsA.x24_eq,
              ‹rbN.x25 = _›.trans hcsA.x25_eq, ‹rbN.x26 = _›.trans hcsA.x26_eq,
              ‹rbN.x27 = _›.trans hcsA.x27_eq, ‹rbN.x28 = _›.trans hcsA.x28_eq,
              rfl, rfl,
              (congrArg _ ‹rbN.simd.v8 = _›).trans hcsA.d8_eq, (congrArg _ ‹rbN.simd.v9 = _›).trans hcsA.d9_eq,
              (congrArg _ ‹rbN.simd.v10 = _›).trans hcsA.d10_eq, (congrArg _ ‹rbN.simd.v11 = _›).trans hcsA.d11_eq,
              (congrArg _ ‹rbN.simd.v12 = _›).trans hcsA.d12_eq, (congrArg _ ‹rbN.simd.v13 = _›).trans hcsA.d13_eq,
              (congrArg _ ‹rbN.simd.v14 = _›).trans hcsA.d14_eq, (congrArg _ ‹rbN.simd.v15 = _›).trans hcsA.d15_eq⟩,
             ‹rbN.x0 = _›, ‹rbN.x1 = _›, ‹rbN.x2 = _›, ‹rbN.x3 = _›, ‹rbN.x8 = _›, ‹rbN.x10 = _›,
             ‹rbN.x11 = _›, ‹rbN.x12 = _›, ‹rbN.x13 = _›, ‹rbN.x14 = _›, ‹rbN.x15 = _›,
             ‹rbN.x16 = _›, ‹rbN.x17 = _›, ‹rbN.x18 = _›⟩)
    dsimp only [StrOneLoopState]; ptsTo_focus hayPtr p 1
    sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay (AtomSep.Pure.readSlice hayBs p 1) =
        ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay [hayBs[p]] by rw [strSearcher_readSlice_one hp_lt]]
    dsimp only [StrSearcherOwn]
    norm_regs; conv => arg 3; simp only [hx0, hx1, hx2, hx3, hx8, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hsp_rb]
    sym_steps to 0x080; ptsTo_unfocus hayPtr
    sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs p [hayBs[p]]) =
        ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
    sym_branch htbz
    · have hb_ne : AtomSep.Pure.readSlice hayBs p ([c] : List (BitVec 8)).length ≠ [c] := by
        rw [List.length_singleton, strSearcher_readSlice_one hp_lt]
        intro he; injection he with hce; rw [hce] at htbz
        have hbit : (st.byteset >>> ((c.zeroExtend 64).toNat % 64)).getLsbD 0 = true := by simp [hc_bit]
        rw [hbit] at htbz; cases htbz
      sym_steps to 0x074; rw [hp1_bv]
      sym_generalize_regs rbA keeping [sp, pstate, x0, x1, x2, x3, x8, x10, x11, x12, x13, x14,
        x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; sep_perm)
        (hadvance (BitVec.ofNat 64 (p + 1)) rbA hb_ne ‹rbA.pstate = _›
          ⟨‹rbA.sp = _›,
           ⟨‹rbA.x19 = _›.trans hcs.x19_eq, ‹rbA.x20 = _›.trans hcs.x20_eq,
            ‹rbA.x21 = _›.trans hcs.x21_eq, ‹rbA.x22 = _›.trans hcs.x22_eq,
            ‹rbA.x23 = _›.trans hcs.x23_eq, ‹rbA.x24 = _›.trans hcs.x24_eq,
            ‹rbA.x25 = _›.trans hcs.x25_eq, ‹rbA.x26 = _›.trans hcs.x26_eq,
            ‹rbA.x27 = _›.trans hcs.x27_eq, ‹rbA.x28 = _›.trans hcs.x28_eq,
            rfl, rfl,
            (congrArg _ ‹rbA.simd.v8 = _›).trans hcs.d8_eq, (congrArg _ ‹rbA.simd.v9 = _›).trans hcs.d9_eq,
            (congrArg _ ‹rbA.simd.v10 = _›).trans hcs.d10_eq, (congrArg _ ‹rbA.simd.v11 = _›).trans hcs.d11_eq,
            (congrArg _ ‹rbA.simd.v12 = _›).trans hcs.d12_eq, (congrArg _ ‹rbA.simd.v13 = _›).trans hcs.d13_eq,
            (congrArg _ ‹rbA.simd.v14 = _›).trans hcs.d14_eq, (congrArg _ ‹rbA.simd.v15 = _›).trans hcs.d15_eq⟩,
           ‹rbA.x0 = _›, ‹rbA.x1 = _›, ‹rbA.x2 = _›, ‹rbA.x3 = _›, ‹rbA.x8 = _›, ‹rbA.x10 = _›,
           ‹rbA.x11 = _›, ‹rbA.x12 = _›, ‹rbA.x13 = _›, ‹rbA.x14 = _›, ‹rbA.x15 = _›,
           ‹rbA.x16 = _›, ‹rbA.x17 = _›, ‹rbA.x18 = _›⟩)
    · ptsTo_focus hayPtr p 1
      sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay (AtomSep.Pure.readSlice hayBs p 1) =
          ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay [hayBs[p]] by rw [strSearcher_readSlice_one hp_lt]]
      sym_steps to 0x0bc; ptsTo_unfocus hayPtr
      sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs p [hayBs[p]]) =
          ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
      sym_branch hcmp
      · have hce : c = hayBs[p] := by rw [zext32_beq_u8_iff] at hcmp; exact beq_iff_eq.mp hcmp
        have hsome : Pure.findSubstrFrom hayBs [c] pos = some p := by
          rw [hfind, Pure.findSubstrFrom_of_match (by simp; omega)
            (by rw [List.length_singleton, strSearcher_readSlice_one hp_lt, hce])]
        stack_frame split outPtr [8, 8, 8]
        sym_steps to 0x214; sym_step
        rw [← hret_addr]
        sym_steps to 0x8
        rw [hp1_bv, hcrit0, hper1]
        sep_rw [strSearcher_merge_out24 outPtr 1#64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 (p + 1))]
        stack_frame join (rb0.sp - 16#64); sym_stack_free
        unfold StrOneRetPost; dsimp only [strSearcherNextMatchFromOneSpec, strSearcherNextMatchFromOnePost]
        rw [hsome, his_per]; dsimp only [StrSearcherOwn]; rw [hcrit0, hper1]
        rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, _, _,
          hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
        sym_ret
      · have hcne : c ≠ hayBs[p] := by intro he; subst he; rw [zext32_beq_u8_iff] at hcmp; simp at hcmp
        have hb_ne : AtomSep.Pure.readSlice hayBs p ([c] : List (BitVec 8)).length ≠ [c] := by
          rw [List.length_singleton, strSearcher_readSlice_one hp_lt]
          intro he; injection he with hce; exact hcne hce.symm
        sym_steps to 0x074; rw [hp1_bv]
        sym_generalize_regs rbA keeping [sp, pstate, x0, x1, x2, x3, x8, x10, x11, x12, x13, x14,
          x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; rw [hcrit0, hper1]; sep_perm)
          (hadvance pf rbA hb_ne ‹rbA.pstate = _›
            ⟨‹rbA.sp = _›,
           ⟨‹rbA.x19 = _›.trans hcs.x19_eq, ‹rbA.x20 = _›.trans hcs.x20_eq,
            ‹rbA.x21 = _›.trans hcs.x21_eq, ‹rbA.x22 = _›.trans hcs.x22_eq,
            ‹rbA.x23 = _›.trans hcs.x23_eq, ‹rbA.x24 = _›.trans hcs.x24_eq,
            ‹rbA.x25 = _›.trans hcs.x25_eq, ‹rbA.x26 = _›.trans hcs.x26_eq,
            ‹rbA.x27 = _›.trans hcs.x27_eq, ‹rbA.x28 = _›.trans hcs.x28_eq,
            rfl, rfl,
            (congrArg _ ‹rbA.simd.v8 = _›).trans hcs.d8_eq, (congrArg _ ‹rbA.simd.v9 = _›).trans hcs.d9_eq,
            (congrArg _ ‹rbA.simd.v10 = _›).trans hcs.d10_eq, (congrArg _ ‹rbA.simd.v11 = _›).trans hcs.d11_eq,
            (congrArg _ ‹rbA.simd.v12 = _›).trans hcs.d12_eq, (congrArg _ ‹rbA.simd.v13 = _›).trans hcs.d13_eq,
            (congrArg _ ‹rbA.simd.v14 = _›).trans hcs.d14_eq, (congrArg _ ‹rbA.simd.v15 = _›).trans hcs.d15_eq⟩,
             ‹rbA.x0 = _›, ‹rbA.x1 = _›, ‹rbA.x2 = _›, ‹rbA.x3 = _›, ‹rbA.x8 = _›, ‹rbA.x10 = _›,
             ‹rbA.x11 = _›, ‹rbA.x12 = _›, ‹rbA.x13 = _›, ‹rbA.x14 = _›, ‹rbA.x15 = _›,
             ‹rbA.x16 = _›, ‹rbA.x17 = _›, ‹rbA.x18 = _›⟩)
  intro rem; induction rem with
  | zero => intro p pf rb hsum hfind hregs; exact hstep p pf rb (by omega) hfind hregs (fun hlt => by omega)
  | succ rem' ih => intro p pf rb hsum hfind hregs; exact hstep p pf rb (by omega) hfind hregs (fun _ pf' rbN => ih (p + 1) pf' rbN (by omega))

private theorem next_match_one_nonper_loop_168 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {rb0 : MachineRegs} {outPtr searcherPtr hayPtr : BitVec 64} {dqHay : Dfrac}
    {hayBs : List (BitVec 8)} {needlePtr : BitVec 64} {dqNeedle : Dfrac}
    {c : BitVec 8} {st : Pure.StrSearcherState} {pos : Nat}
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (htw : Pure.TwoWayValid [c] st) (hnot_per : st.isPeriodic = false)
    (hhay_lt : hayBs.length < 2 ^ 62) (_hhay_bnd : hayPtr.toNat + hayBs.length < 2 ^ 64)
    (hsp0_ge : 16 ≤ rb0.sp.toNat) (hsp0_al : rb0.sp.toNat % 16 = 0) :
    ∀ (rem p : Nat) (pf : BitVec 64) (rb : MachineRegs),
      p + (rem + 1) = hayBs.length →
      Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] p →
      StrOneNonPerRegs rb0 rb outPtr searcherPtr hayPtr needlePtr hayBs.length p st →
      Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x168#64)
        (StrOneLoopState pl rb0 rb outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pf 0xffffffffffffffff#64)
        (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0) := by
  have hc_bit : st.byteset.getLsbD (c.toNat % 64) = true := htw.hbyteset c (by simp)
  have hcrit0 : st.critPos = 0 := by have := htw.hcrit_lt; simp at this; exact this
  have hstep :
      ∀ (p : Nat) (pf : BitVec 64) (rb : MachineRegs),
        p < hayBs.length →
        Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] p →
        StrOneNonPerRegs rb0 rb outPtr searcherPtr hayPtr needlePtr hayBs.length p st →
        (p + 1 < hayBs.length → ∀ (pf' : BitVec 64) (rbN : MachineRegs),
          Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] (p + 1) →
          StrOneNonPerRegs rb0 rbN outPtr searcherPtr hayPtr needlePtr hayBs.length (p + 1) st →
          Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x168#64)
            (StrOneLoopState pl rb0 rbN outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pf' 0xffffffffffffffff#64)
            (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0)) →
        Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x168#64)
          (StrOneLoopState pl rb0 rb outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pf 0xffffffffffffffff#64)
          (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0) := by
    intro p pf rb hp_lt hfind hregs hcont
    rcases hregs with ⟨hsp_rb, hcs, hx0, hx1, hx2, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18⟩
    have hsp_al := strSearcher_spAligned_sub16 hsp0_al hsp_rb
    have hp1_bv : BitVec.ofNat 64 p + 1#64 = BitVec.ofNat 64 (p + 1) := strSearcher_bv64_ofNat_add p 1
    have hneg_neg : 0#64 - (0#64 - BitVec.ofNat 64 p - 1#64) = BitVec.ofNat 64 (p + 1) := by
      rw [← hp1_bv]; simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.zero_add]
    have hadvance :
        ∀ (pfNext : BitVec 64) (rb164 : MachineRegs),
          AtomSep.Pure.readSlice hayBs p ([c] : List (BitVec 8)).length ≠ [c] →
          rb164.pstate = subPState (BitVec.ofNat 64 (p + 1)) (BitVec.ofNat 64 hayBs.length) →
          StrOneNonPerRegs rb0 rb164 outPtr searcherPtr hayPtr needlePtr hayBs.length (p + 1) st →
          Reaches onExit (pl.atomAddr strSearcherCanonMainAtom.id + 0x164#64)
            (StrOneLoopState pl rb0 rb164 outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pfNext 0xffffffffffffffff#64)
            (StrOneRetPost outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos rb0) := by
      intro pfNext rb164 hb_ne hpstA hregsA
      rcases hregsA with ⟨hspA, hcsA, hx0A, hx1A, hx2A, hx8A, hx9A, hx10A, hx11A, hx12A, hx13A, hx14A, hx15A, hx16A, hx17A, hx18A⟩
      have hfind' : Pure.findSubstrFrom hayBs [c] pos = Pure.findSubstrFrom hayBs [c] (p + 1) := by
        rw [hfind, Pure.findSubstrFrom_of_ne (by simp; omega) hb_ne]
      have hspA_al := strSearcher_spAligned_sub16 hsp0_al hspA
      dsimp only [StrOneLoopState]
      norm_regs; conv => arg 3; simp only [hspA, hpstA, hx0A, hx1A, hx2A, hx8A, hx9A, hx10A, hx11A, hx12A, hx13A, hx14A, hx15A, hx16A, hx17A, hx18A]
      sym_branch hge
      · have hge_nat : hayBs.length ≤ p + 1 :=
          (strSearcher_bv64_ule_iff (by omega) (by omega)).mp (by simpa [BitVec.le_def] using hge)
        have hnone : Pure.findSubstrFrom hayBs [c] pos = none := by
          rw [hfind', Pure.findSubstrFrom_of_gt (by simp; omega)]
        sym_generalize_regs rbE keeping [sp, x0, x8, x10, x19, x20, x21, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        have hep := next_match_one_none_1e0 (onExit := onExit) (pl := pl)
          (hayPtr := hayPtr) (dqHay := dqHay) (needlePtr := needlePtr) (dqNeedle := dqNeedle)
          hret_addr hsp0_ge hsp0_al hnone ‹rbE.sp = _›
          ⟨‹rbE.x19 = _›.trans hcsA.x19_eq, ‹rbE.x20 = _›.trans hcsA.x20_eq,
           ‹rbE.x21 = _›.trans hcsA.x21_eq, ‹rbE.x22 = _›.trans hcsA.x22_eq,
           ‹rbE.x23 = _›.trans hcsA.x23_eq, ‹rbE.x24 = _›.trans hcsA.x24_eq,
           ‹rbE.x25 = _›.trans hcsA.x25_eq, ‹rbE.x26 = _›.trans hcsA.x26_eq,
           ‹rbE.x27 = _›.trans hcsA.x27_eq, ‹rbE.x28 = _›.trans hcsA.x28_eq,
           rfl, rfl,
           (congrArg _ ‹rbE.simd.v8 = _›).trans hcsA.d8_eq, (congrArg _ ‹rbE.simd.v9 = _›).trans hcsA.d9_eq,
           (congrArg _ ‹rbE.simd.v10 = _›).trans hcsA.d10_eq, (congrArg _ ‹rbE.simd.v11 = _›).trans hcsA.d11_eq,
           (congrArg _ ‹rbE.simd.v12 = _›).trans hcsA.d12_eq, (congrArg _ ‹rbE.simd.v13 = _›).trans hcsA.d13_eq,
           (congrArg _ ‹rbE.simd.v14 = _›).trans hcsA.d14_eq, (congrArg _ ‹rbE.simd.v15 = _›).trans hcsA.d15_eq⟩
          ‹rbE.x0 = _› ‹rbE.x8 = _› ‹rbE.x10 = _› (st := st) (pf := pfNext)
        rw [hnot_per] at hep
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; sep_perm) hep
      · have hlt_next : p + 1 < hayBs.length := by
          have hnot : ¬ (BitVec.ofNat 64 hayBs.length ≤ BitVec.ofNat 64 (p + 1)) := by
            simpa [BitVec.le_def] using hge
          rw [strSearcher_bv64_ule_iff (by omega) (by omega)] at hnot; omega
        sym_generalize_regs rbN keeping [sp, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14,
          x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; sep_perm)
          (hcont hlt_next pfNext rbN hfind'
            ⟨‹rbN.sp = _›,
             ⟨‹rbN.x19 = _›.trans hcsA.x19_eq, ‹rbN.x20 = _›.trans hcsA.x20_eq,
              ‹rbN.x21 = _›.trans hcsA.x21_eq, ‹rbN.x22 = _›.trans hcsA.x22_eq,
              ‹rbN.x23 = _›.trans hcsA.x23_eq, ‹rbN.x24 = _›.trans hcsA.x24_eq,
              ‹rbN.x25 = _›.trans hcsA.x25_eq, ‹rbN.x26 = _›.trans hcsA.x26_eq,
              ‹rbN.x27 = _›.trans hcsA.x27_eq, ‹rbN.x28 = _›.trans hcsA.x28_eq,
              rfl, rfl,
              (congrArg _ ‹rbN.simd.v8 = _›).trans hcsA.d8_eq, (congrArg _ ‹rbN.simd.v9 = _›).trans hcsA.d9_eq,
              (congrArg _ ‹rbN.simd.v10 = _›).trans hcsA.d10_eq, (congrArg _ ‹rbN.simd.v11 = _›).trans hcsA.d11_eq,
              (congrArg _ ‹rbN.simd.v12 = _›).trans hcsA.d12_eq, (congrArg _ ‹rbN.simd.v13 = _›).trans hcsA.d13_eq,
              (congrArg _ ‹rbN.simd.v14 = _›).trans hcsA.d14_eq, (congrArg _ ‹rbN.simd.v15 = _›).trans hcsA.d15_eq⟩,
             ‹rbN.x0 = _›, ‹rbN.x1 = _›, ‹rbN.x2 = _›, ‹rbN.x8 = _›, ‹rbN.x9 = _›, ‹rbN.x10 = _›,
             ‹rbN.x11 = _›, ‹rbN.x12 = _›, ‹rbN.x13 = _›, ‹rbN.x14 = _›, ‹rbN.x15 = _›,
             ‹rbN.x16 = _›, ‹rbN.x17 = _›, ‹rbN.x18 = _›⟩)
    dsimp only [StrOneLoopState]; ptsTo_focus hayPtr p 1
    sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay (AtomSep.Pure.readSlice hayBs p 1) =
        ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay [hayBs[p]] by rw [strSearcher_readSlice_one hp_lt]]
    dsimp only [StrSearcherOwn]
    norm_regs; conv => arg 3; simp only [hx0, hx1, hx2, hx8, hx9, hx10, hx11, hx12, hx13, hx14, hx15, hx16, hx17, hx18, hsp_rb]
    sym_steps to 0x170; ptsTo_unfocus hayPtr
    sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs p [hayBs[p]]) =
        ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
    sym_branch htbz
    · have hb_ne : AtomSep.Pure.readSlice hayBs p ([c] : List (BitVec 8)).length ≠ [c] := by
        rw [List.length_singleton, strSearcher_readSlice_one hp_lt]
        intro he; injection he with hce; rw [hce] at htbz
        have hbit : (st.byteset >>> ((c.zeroExtend 64).toNat % 64)).getLsbD 0 = true := by simp [hc_bit]
        rw [hbit] at htbz; cases htbz
      sym_steps to 0x164; rw [hp1_bv]
      sym_generalize_regs rbA keeping [sp, pstate, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14,
        x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
      exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; sep_perm)
        (hadvance (BitVec.ofNat 64 (p + 1)) rbA hb_ne ‹rbA.pstate = _›
          ⟨‹rbA.sp = _›,
           ⟨‹rbA.x19 = _›.trans hcs.x19_eq, ‹rbA.x20 = _›.trans hcs.x20_eq,
            ‹rbA.x21 = _›.trans hcs.x21_eq, ‹rbA.x22 = _›.trans hcs.x22_eq,
            ‹rbA.x23 = _›.trans hcs.x23_eq, ‹rbA.x24 = _›.trans hcs.x24_eq,
            ‹rbA.x25 = _›.trans hcs.x25_eq, ‹rbA.x26 = _›.trans hcs.x26_eq,
            ‹rbA.x27 = _›.trans hcs.x27_eq, ‹rbA.x28 = _›.trans hcs.x28_eq,
            rfl, rfl,
            (congrArg _ ‹rbA.simd.v8 = _›).trans hcs.d8_eq, (congrArg _ ‹rbA.simd.v9 = _›).trans hcs.d9_eq,
            (congrArg _ ‹rbA.simd.v10 = _›).trans hcs.d10_eq, (congrArg _ ‹rbA.simd.v11 = _›).trans hcs.d11_eq,
            (congrArg _ ‹rbA.simd.v12 = _›).trans hcs.d12_eq, (congrArg _ ‹rbA.simd.v13 = _›).trans hcs.d13_eq,
            (congrArg _ ‹rbA.simd.v14 = _›).trans hcs.d14_eq, (congrArg _ ‹rbA.simd.v15 = _›).trans hcs.d15_eq⟩,
           ‹rbA.x0 = _›, ‹rbA.x1 = _›, ‹rbA.x2 = _›, ‹rbA.x8 = _›, ‹rbA.x9 = _›, ‹rbA.x10 = _›,
           ‹rbA.x11 = _›, ‹rbA.x12 = _›, ‹rbA.x13 = _›, ‹rbA.x14 = _›, ‹rbA.x15 = _›,
           ‹rbA.x16 = _›, ‹rbA.x17 = _›, ‹rbA.x18 = _›⟩)
    · ptsTo_focus hayPtr p 1
      sep_rw [show ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay (AtomSep.Pure.readSlice hayBs p 1) =
          ptsTo (hayPtr + BitVec.ofNat 64 p) dqHay [hayBs[p]] by rw [strSearcher_readSlice_one hp_lt]]
      sym_steps to 0x1a0; ptsTo_unfocus hayPtr
      sep_rw [show ptsTo hayPtr dqHay (AtomSep.Pure.writeSlice hayBs p [hayBs[p]]) =
          ptsTo hayPtr dqHay hayBs by rw [strSearcher_writeSlice_one]]
      sym_branch hcmp
      · have hce : c = hayBs[p] := by rw [zext32_beq_u8_iff] at hcmp; exact beq_iff_eq.mp hcmp
        have hsome : Pure.findSubstrFrom hayBs [c] pos = some p := by
          rw [hfind, Pure.findSubstrFrom_of_match (by simp; omega)
            (by rw [List.length_singleton, strSearcher_readSlice_one hp_lt, hce])]
        stack_frame split outPtr [8, 8, 8]
        sym_steps to 0x214; sym_step
        rw [← hret_addr]
        sym_steps to 0x8
        rw [hp1_bv, hcrit0]
        sep_rw [strSearcher_merge_out24 outPtr 1#64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 (p + 1))]
        stack_frame join (rb0.sp - 16#64); sym_stack_free
        unfold StrOneRetPost; dsimp only [strSearcherNextMatchFromOneSpec, strSearcherNextMatchFromOnePost]
        rw [hsome, hnot_per]; dsimp only [StrSearcherOwn]; rw [hcrit0]
        rcases hcs with ⟨hx19, hx20, hx21, hx22, hx23, hx24, hx25, hx26, hx27, hx28, _, _,
          hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
        sym_ret
      · have hcne : c ≠ hayBs[p] := by intro he; subst he; rw [zext32_beq_u8_iff] at hcmp; simp at hcmp
        have hb_ne : AtomSep.Pure.readSlice hayBs p ([c] : List (BitVec 8)).length ≠ [c] := by
          rw [List.length_singleton, strSearcher_readSlice_one hp_lt]
          intro he; injection he with hce; exact hcne hce.symm
        sym_steps to 0x164; rw [hneg_neg]
        sym_generalize_regs rbA keeping [sp, pstate, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14,
          x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; rw [hcrit0]; sep_perm)
          (hadvance pf rbA hb_ne ‹rbA.pstate = _›
            ⟨‹rbA.sp = _›,
           ⟨‹rbA.x19 = _›.trans hcs.x19_eq, ‹rbA.x20 = _›.trans hcs.x20_eq,
            ‹rbA.x21 = _›.trans hcs.x21_eq, ‹rbA.x22 = _›.trans hcs.x22_eq,
            ‹rbA.x23 = _›.trans hcs.x23_eq, ‹rbA.x24 = _›.trans hcs.x24_eq,
            ‹rbA.x25 = _›.trans hcs.x25_eq, ‹rbA.x26 = _›.trans hcs.x26_eq,
            ‹rbA.x27 = _›.trans hcs.x27_eq, ‹rbA.x28 = _›.trans hcs.x28_eq,
            rfl, rfl,
            (congrArg _ ‹rbA.simd.v8 = _›).trans hcs.d8_eq, (congrArg _ ‹rbA.simd.v9 = _›).trans hcs.d9_eq,
            (congrArg _ ‹rbA.simd.v10 = _›).trans hcs.d10_eq, (congrArg _ ‹rbA.simd.v11 = _›).trans hcs.d11_eq,
            (congrArg _ ‹rbA.simd.v12 = _›).trans hcs.d12_eq, (congrArg _ ‹rbA.simd.v13 = _›).trans hcs.d13_eq,
            (congrArg _ ‹rbA.simd.v14 = _›).trans hcs.d14_eq, (congrArg _ ‹rbA.simd.v15 = _›).trans hcs.d15_eq⟩,
             ‹rbA.x0 = _›, ‹rbA.x1 = _›, ‹rbA.x2 = _›, ‹rbA.x8 = _›, ‹rbA.x9 = _›, ‹rbA.x10 = _›,
             ‹rbA.x11 = _›, ‹rbA.x12 = _›, ‹rbA.x13 = _›, ‹rbA.x14 = _›, ‹rbA.x15 = _›,
             ‹rbA.x16 = _›, ‹rbA.x17 = _›, ‹rbA.x18 = _›⟩)
  intro rem; induction rem with
  | zero => intro p pf rb hsum hfind hregs; exact hstep p pf rb (by omega) hfind hregs (fun hlt => by omega)
  | succ rem' ih => intro p pf rb hsum hfind hregs; exact hstep p pf rb (by omega) hfind hregs (fun _ pf' rbN => ih (p + 1) pf' rbN (by omega))

private theorem str_searcher_next_match_from_one_canon_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement)
    (hret_addr : pl.atomAddr strSearcherCanonRetAtom.id =
      pl.atomAddr strSearcherCanonMainAtom.id + 0x34c#64)
    (outPtr searcherPtr hayPtr : BitVec 64) (dqHay : Dfrac) (hayBs : List (BitVec 8))
    (needlePtr : BitVec 64) (dqNeedle : Dfrac) (c : BitVec 8)
    (st : Pure.StrSearcherState) (pos : Nat) :
    AbiCallOk onExit (pl.atomAddr strSearcherCanonMainAtom.id)
      (CodeAtomLoaded strSearcherCanonMainAtom pl ∗ CodeAtomLoaded strSearcherCanonRetAtom pl)
      (strSearcherNextMatchFromOneSpec outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos) := by
  sym_open_inv as ⟨htw, hpos_le, hhay_lt, hhay_bnd, _hndl_bnd, _hout_bnd, _hout_al,
    _hsearch_bnd, _hsearch_al, hx0, hx8⟩
  have hsp0_al : rb0.sp.toNat % 16 = 0 := hsp
  have hcrit0 : st.critPos = 0 := by have := htw.hcrit_lt; simp at this; exact this
  have hsp_al0 := AtomSep.spAligned_of_mod16 hsp0_al
  sym_stack_alloc 16
  have hsp0_ge : 16 ≤ rb0.sp.toNat := hsp_bound
  dsimp only [StrSearcherOwn]; norm_regs
  conv => arg 3; simp only [hx0, hx8, hcrit0]
  cases his_per : st.isPeriodic
  · have hper_eq : st.period = 2 := by
      obtain ⟨hp, _⟩ := htw.hnonperiodic_props his_per
      simp [hcrit0] at hp; exact hp
    sym_steps to 0x138
    by_cases hpeq : pos = hayBs.length
    · subst hpeq
      have hnone : Pure.findSubstrFrom hayBs [c] hayBs.length = none :=
        Pure.findSubstrFrom_of_gt (by simp)
      sym_branch hge
      · sym_generalize_regs rbE keeping [sp, x0, x8, x10, x19, x20, x21, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        have hep := next_match_one_none_1e0 (onExit := onExit) (pl := pl)
          (hayPtr := hayPtr) (dqHay := dqHay) (needlePtr := needlePtr) (dqNeedle := dqNeedle)
          hret_addr hsp0_ge hsp0_al hnone ‹rbE.sp = _›
          (by constructor <;> simp [*])
          ‹rbE.x0 = _› ‹rbE.x8 = _› ‹rbE.x10 = _› (st := st)
          (pf := BitVec.ofNat 64 hayBs.length)
        rw [his_per] at hep
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; rw [hcrit0]; sep_perm) hep
      · exfalso; simp at hge
    · have hpos_lt : pos < hayBs.length := by omega
      have hnot_ge : ¬ (BitVec.ofNat 64 pos ≥ BitVec.ofNat 64 hayBs.length) := by
        change ¬ (BitVec.ofNat 64 hayBs.length ≤ BitVec.ofNat 64 pos)
        rw [strSearcher_bv64_ule_iff (by omega) (by omega)]; omega
      sym_branch hge
      · exact absurd (by simpa [BitVec.le_def] using hge) hnot_ge
      · sym_steps to 0x168
        sym_generalize_regs rbInit keeping [sp, x0, x1, x2, x8, x9, x10, x11, x12, x13, x14,
          x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        have hloop := next_match_one_nonper_loop_168 (onExit := onExit) (pl := pl)
          (hayPtr := hayPtr) (dqHay := dqHay) (needlePtr := needlePtr) (dqNeedle := dqNeedle)
          hret_addr htw his_per hhay_lt hhay_bnd hsp0_ge hsp0_al
          (hayBs.length - 1 - pos) pos (BitVec.ofNat 64 pos) rbInit (by omega) rfl
          ⟨‹rbInit.sp = _›, by constructor <;> simp [*],
           ‹rbInit.x0 = _›, ‹rbInit.x1 = _›, ‹rbInit.x2 = _›, ‹rbInit.x8 = _›, ‹rbInit.x9 = _›,
           ‹rbInit.x10 = _›, ‹rbInit.x11 = _›, ‹rbInit.x12 = _›, ‹rbInit.x13 = _›, ‹rbInit.x14 = _›,
           ‹rbInit.x15 = _›, ‹rbInit.x16 = _›, ‹rbInit.x17 = _›, ‹rbInit.x18 = _›⟩
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; rw [hcrit0]; sep_perm) hloop
  · have hper1 : st.period = 1 := by
      obtain ⟨_, hcp, _, _⟩ := htw.hperiodic_props his_per
      have hp1 := htw.hper_pos; simp [hcrit0] at hcp; omega
    sym_steps to 0x034
    by_cases hpeq : pos = hayBs.length
    · subst hpeq
      have hnone : Pure.findSubstrFrom hayBs [c] hayBs.length = none :=
        Pure.findSubstrFrom_of_gt (by simp)
      sym_branch hge
      · sym_generalize_regs rbE keeping [sp, x0, x8, x10, x19, x20, x21, x22, x23, x24,
          x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        have hep := next_match_one_none_1e0 (onExit := onExit) (pl := pl)
          (hayPtr := hayPtr) (dqHay := dqHay) (needlePtr := needlePtr) (dqNeedle := dqNeedle)
          hret_addr hsp0_ge hsp0_al hnone ‹rbE.sp = _›
          (by constructor <;> simp [*])
          ‹rbE.x0 = _› ‹rbE.x8 = _› ‹rbE.x10 = _› (st := st)
          (pf := BitVec.ofNat 64 hayBs.length)
        rw [his_per] at hep
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; rw [hcrit0]; sep_perm) hep
      · exfalso; simp at hge
    · have hpos_lt : pos < hayBs.length := by omega
      have hnot_ge : ¬ (BitVec.ofNat 64 pos ≥ BitVec.ofNat 64 hayBs.length) := by
        change ¬ (BitVec.ofNat 64 hayBs.length ≤ BitVec.ofNat 64 pos)
        rw [strSearcher_bv64_ule_iff (by omega) (by omega)]; omega
      sym_branch hge
      · exact absurd (by simpa [BitVec.le_def] using hge) hnot_ge
      · sym_steps to 0x078
        sym_generalize_regs rbInit keeping [sp, x0, x1, x2, x3, x8, x10, x11, x12, x13, x14,
          x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, v8, v9, v10, v11, v12, v13, v14, v15]
        have hloop := next_match_one_per_loop_078 (onExit := onExit) (pl := pl)
          (hayPtr := hayPtr) (dqHay := dqHay) (needlePtr := needlePtr) (dqNeedle := dqNeedle)
          hret_addr htw his_per hhay_lt hhay_bnd hsp0_ge hsp0_al
          (hayBs.length - 1 - pos) pos (BitVec.ofNat 64 pos) rbInit (by omega) rfl
          ⟨‹rbInit.sp = _›, by constructor <;> simp [*],
           ‹rbInit.x0 = _›, ‹rbInit.x1 = _›, ‹rbInit.x2 = _›, ‹rbInit.x3 = _›, ‹rbInit.x8 = _›,
           ‹rbInit.x10 = _›, ‹rbInit.x11 = _›, ‹rbInit.x12 = _›, ‹rbInit.x13 = _›, ‹rbInit.x14 = _›,
           ‹rbInit.x15 = _›, ‹rbInit.x16 = _›, by rw [‹rbInit.x17 = _›, hper1], ‹rbInit.x18 = _›⟩
        exact Reaches.mono_pre (by dsimp only [StrOneLoopState, StrSearcherOwn]; rw [hcrit0]; sep_perm) hloop

/-- Placement-polymorphic multi-call template theorem for ANY crate's 221-instruction (`884 B`)
    `<core::str::pattern::StrSearcher as Searcher>::next_match` atom matching
    `StrSearcherNextMatchAtomOk`, specialized to any 1-byte needle `[c]` from arbitrary
    `pos ≤ hayBs.length`. -/
theorem str_searcher_next_match_from_one_atom_ok (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (atom : CodeAtom) (hok : StrSearcherNextMatchAtomOk atom)
    (outPtr searcherPtr hayPtr : BitVec 64) (dqHay : Dfrac) (hayBs : List (BitVec 8))
    (needlePtr : BitVec 64) (dqNeedle : Dfrac) (c : BitVec 8)
    (st : Pure.StrSearcherState) (pos : Nat) :
    AbiCallOk onExit (pl.atomAddr atom.id) (CodeAtomLoaded atom pl)
      (strSearcherNextMatchFromOneSpec outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos) := by
  let pl' := strSearcherTplPlacement pl atom.id
  have hmain_addr : pl'.atomAddr strSearcherCanonMainAtom.id = pl.atomAddr atom.id := by
    simp [pl', strSearcherTplPlacement, strSearcherCanonMainAtom]
  have hret_addr : pl'.atomAddr strSearcherCanonRetAtom.id =
      pl'.atomAddr strSearcherCanonMainAtom.id + 0x34c#64 := by
    simp [pl', strSearcherTplPlacement, strSearcherCanonMainAtom, strSearcherCanonRetAtom,
      strSearcherCanonMainAtomId, strSearcherCanonRetAtomId]
  rw [← hmain_addr]
  exact AbiCallOk.mono_ctx (strSearcher_canon_entails hok)
    (str_searcher_next_match_from_one_canon_ok onExit pl' hret_addr
      outPtr searcherPtr hayPtr dqHay hayBs needlePtr dqNeedle c st pos)

end VerifiedLibraries.RustStd

end
