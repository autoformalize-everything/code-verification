/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64AtomBridge
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Generated.SigactionLibcV4
public import VerifiedLibraries.MuslRust.Proofs.V4.CcTable
public import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomBridge
import VerifiedLibraries.MuslRust.Proofs.V4.MuslAtomViews
import ProofLib.Core.V4.L2.Raise
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.WP.Refinement
import ProofLib.Object.ElfSlice

/-!
# ProofLib V4 Lowering Certificates for `__libc_sigaction` (`SigactionLibcV4`)

Provides the placement-generic cyclic V4 lowering theorem (`libc_sigaction_lower_l2`) for
`libc_sigactionAtom` (`424` bytes, `106` insns, `21` basic blocks, `112`-byte frame + `32`-byte
callee stack = `144`-byte `stackNeed`), covering:
- 32-bit LL/SC `ldaxr`/`orr`/`stlxr` on `handler_set[0..1]`,
- adjacent `ADRP+ADD` (`handler_set`) and interleaved standalone `ADRP` + `ADD`/`LDRB`/`LDR`/`STR`
  (`__libc+1`, `unmask_done`, `__eintr_valid_flag`, `__restore`, `__restore_rt`),
- both returning `SVC #0` syscalls (`+0xd4` `SYS_rt_sigprocmask` and `+0x158` `SYS_rt_sigaction`),
- all three `.call26` sites (`+0x138` `memcpy`, `+0x170` `__syscall_ret`, `+0x1a0` `memcpy`), with
  per-site veneer splitting at `+0x138` and `+0x1a0` so specs whose path skips an unused `memcpy`
  need only `hven_170`.

Cert 1 (`checkMuslAtom`) and Cert 2 (`checkRaise .erased`) are kernel-verified via `decide +kernel`.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.L1 ProofLib.V4.L2 ProofLib.Arm64.V4
open VerifiedLibraries.MuslRust

/-! ## 1. Exported Frame Chunks -/

public section

/-- Stack frame layout for `libc_sigactionAtom`: `5` callee-saved slots (`-112..-80`), `8` bytes
    padding (`-72`), and a `64`-byte local alloca (`-64..0`) holding `ksa` (`+0..32`) and
    `ksa_old` / `sigprocmask` set (`+32..64`). -/
@[expose] def libcSigactionChunks : List FrameChunk :=
  [.saved, .saved, .saved, .saved, .saved, .pad 8, .localAlloca 0 64]

/-- Non-null and non-wrapping address bounds for `ab 0` (`ksa`) and `ab 0 + 32#64` (`ksa_old`)
    derived from `MuslFrameChunksAbLayout 112 144 libcSigactionChunks ab`. -/
theorem libcSigaction_ab_bounds {ab : AllocaId → BitVec 64}
    (hab : MuslFrameChunksAbLayout 112 144 libcSigactionChunks ab) :
    ab 0 ≠ 0#64 ∧
    (ab 0).toNat + 64 ≤ 2 ^ 64 ∧
    (ab 0 + 24#64).toNat + 8 ≤ 2 ^ 64 ∧
    ab 0 + 32#64 ≠ 0#64 ∧
    (ab 0 + 32#64).toNat + 32 ≤ 2 ^ 64 ∧
    (ab 0 + 56#64).toNat + 8 ≤ 2 ^ 64 := by
  rcases hab with ⟨sp0, _, h112, h144, rfl⟩
  have hsp_lt : sp0.toNat < 2 ^ 64 := sp0.isLt
  have hbase : frameChunksAb sp0 112 libcSigactionChunks 0 = sp0 + BitVec.ofInt 64 (-64) := rfl
  have hab0_nat : (frameChunksAb sp0 112 libcSigactionChunks 0).toNat = sp0.toNat - 64 := by
    rw [hbase, BitVec.toNat_add, BitVec.toNat_ofInt]
    have hmod : ((-64 : Int) % ((2 ^ 64 : Nat) : Int)).toNat = 2 ^ 64 - 64 := by decide
    rw [hmod]
    have h1 : sp0.toNat + (2 ^ 64 - 64) = (sp0.toNat - 64) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hab24_nat : (frameChunksAb sp0 112 libcSigactionChunks 0 + 24#64).toNat = sp0.toNat - 40 := by
    rw [BitVec.toNat_add, hab0_nat]
    change (sp0.toNat - 64 + 24) % 2 ^ 64 = sp0.toNat - 40
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hab32_nat : (frameChunksAb sp0 112 libcSigactionChunks 0 + 32#64).toNat = sp0.toNat - 32 := by
    rw [BitVec.toNat_add, hab0_nat]
    change (sp0.toNat - 64 + 32) % 2 ^ 64 = sp0.toNat - 32
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hab56_nat : (frameChunksAb sp0 112 libcSigactionChunks 0 + 56#64).toNat = sp0.toNat - 8 := by
    rw [BitVec.toNat_add, hab0_nat]
    change (sp0.toNat - 64 + 56) % 2 ^ 64 = sp0.toNat - 8
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨?_, by omega, by omega, ?_, by omega, by omega⟩
  · intro hz; have h0 : (frameChunksAb sp0 112 libcSigactionChunks 0).toNat = 0 := by rw [hz]; rfl
    omega
  · intro hz
    have h0 : (frameChunksAb sp0 112 libcSigactionChunks 0 + 32#64).toNat = 0 := by rw [hz]; rfl
    omega

end -- public section

/-! ## 2. Private Per-Site `.call26` Veneer Splitting & Cert 1 / Cert 2 -/

private def libcSigactionMaskPl (pl : LinkPlacement) : LinkPlacement :=
  { pl with
    veneerAt := fun id off =>
      if id == libc_sigactionAtom.id && (off == 0x138 || off == 0x1a0) then none
      else pl.veneerAt id off
    symAddr := fun s =>
      if s == "__memcpy_138" then (pl.veneerAt libc_sigactionAtom.id 0x138).getD (pl.symAddr "memcpy")
      else if s == "__memcpy_1a0" then (pl.veneerAt libc_sigactionAtom.id 0x1a0).getD (pl.symAddr "memcpy")
      else pl.symAddr s }

private theorem libc_sigactionAtom_relocs_wf :
    ∀ r ∈ libc_sigactionAtom.relocs,
      (r.offset = 0x138 → r.kind = .call26 ∧ r.target = .sym "memcpy" false ∧ r.addend = 0) ∧
      (r.offset = 0x1a0 → r.kind = .call26 ∧ r.target = .sym "memcpy" false ∧ r.addend = 0) ∧
      (r.kind = .call26 ∨ r.kind = .jump26 → r.offset = 0x138 ∨ r.offset = 0x170 ∨ r.offset = 0x1a0) ∧
      (r.target ≠ .sym "__memcpy_138" false ∧ r.target ≠ .sym "__memcpy_1a0" false ∧
       r.target ≠ .sym "__memcpy_138" true ∧ r.target ≠ .sym "__memcpy_1a0" true) ∧
      (r.kind ≠ .adrGotPage ∧ r.kind ≠ .ld64GotLo12Nc ∧
       r.kind ≠ .tlsieAdrGottprelPage21 ∧ r.kind ≠ .tlsieLd64GottprelLo12Nc) ∧
      (r.kind = .call26 ∨ r.kind = .adrpHi21 ∨ r.kind = .addLo12 ∨
       r.kind = .ldst8Lo12 ∨ r.kind = .ldst32Lo12) := by
  decide

private theorem splitMemcpyReloc_offset (r : RelocSite) : (splitMemcpyReloc r).offset = r.offset := by
  unfold splitMemcpyReloc
  split
  · rfl
  · split <;> rfl

private theorem splitMemcpyReloc_kind (r : RelocSite) : (splitMemcpyReloc r).kind = r.kind := by
  unfold splitMemcpyReloc
  split
  · rfl
  · split <;> rfl

private theorem relocSiteAt_map_split (rs : List RelocSite) (off : Nat) :
    relocSiteAt (rs.map splitMemcpyReloc) off = (relocSiteAt rs off).map splitMemcpyReloc := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      unfold relocSiteAt
      simp only [List.map_cons, List.find?_cons, splitMemcpyReloc_offset]
      cases h : (r.offset == off)
      · exact ih
      · rfl

private theorem libc_sigaction_noGotTls (off : Nat) :
    relaxableGotPairAt libc_sigactionAtom off = none ∧
    relaxableGotPairAt libcSigactionSplitAtom off = none ∧
    relaxableTlsIePairAt libc_sigactionAtom off = none ∧
    relaxableTlsIePairAt libcSigactionSplitAtom off = none := by
  have hk : ∀ r, relocSiteAt libc_sigactionAtom.relocs off = some r →
      r.kind ≠ .adrGotPage ∧ r.kind ≠ .tlsieAdrGottprelPage21 := fun r h => by
    have hwf := libc_sigactionAtom_relocs_wf r (relocSiteAt_some h).1
    exact ⟨hwf.2.2.2.2.1.1, hwf.2.2.2.2.1.2.2.1⟩
  have hks : ∀ r, relocSiteAt libcSigactionSplitAtom.relocs off = some r →
      r.kind ≠ .adrGotPage ∧ r.kind ≠ .tlsieAdrGottprelPage21 := fun r h => by
    simp only [libcSigactionSplitAtom, relocSiteAt_map_split] at h
    cases h0 : relocSiteAt libc_sigactionAtom.relocs off with
    | none => simp [h0] at h
    | some r0 =>
        rw [h0] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        rw [splitMemcpyReloc_kind]; exact hk r0 h0
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold relaxableGotPairAt
    cases h : relocSiteAt libc_sigactionAtom.relocs off with
    | none => rfl
    | some r =>
        dsimp only; have hne := (hk r h).1
        cases hk0 : r.kind <;> simp_all
  · unfold relaxableGotPairAt
    cases h : relocSiteAt libcSigactionSplitAtom.relocs off with
    | none => rfl
    | some r =>
        dsimp only; have hne := (hks r h).1
        cases hk0 : r.kind <;> simp_all
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt libc_sigactionAtom.relocs off with
    | none => rfl
    | some r =>
        dsimp only; have hne := (hk r h).2
        cases hk0 : r.kind <;> simp_all
  · unfold relaxableTlsIePairAt
    cases h : relocSiteAt libcSigactionSplitAtom.relocs off with
    | none => rfl
    | some r =>
        dsimp only; have hne := (hks r h).2
        cases hk0 : r.kind <;> simp_all

private theorem libc_sigaction_adrpAdd_eq (off : Nat) :
    relaxableAdrpAddAt libcSigactionSplitAtom off = relaxableAdrpAddAt libc_sigactionAtom off := by
  unfold relaxableAdrpAddAt
  simp only [libcSigactionSplitAtom, relocSiteAt_map_split]
  cases h1 : relocSiteAt libc_sigactionAtom.relocs off with
  | none => rfl
  | some r1 =>
      have hwf1 := libc_sigactionAtom_relocs_wf r1 (relocSiteAt_some h1).1
      cases h2 : relocSiteAt libc_sigactionAtom.relocs (off + 4) with
      | none =>
          simp [splitMemcpyReloc_kind]
      | some r2 =>
          have hwf2 := libc_sigactionAtom_relocs_wf r2 (relocSiteAt_some h2).1
          by_cases hAdrp : r1.kind = .adrpHi21
          · have hne1_138 : r1.offset ≠ 0x138 := fun he => by
              have := (hwf1.1 he).1; rw [hAdrp] at this; cases this
            have hne1_1a0 : r1.offset ≠ 0x1a0 := fun he => by
              have := (hwf1.2.1 he).1; rw [hAdrp] at this; cases this
            have hr1 : splitMemcpyReloc r1 = r1 := by
              unfold splitMemcpyReloc; simp [hne1_138, hne1_1a0]
            by_cases hAdd : r2.kind = .addLo12
            · have hne2_138 : r2.offset ≠ 0x138 := fun he => by
                have := (hwf2.1 he).1; rw [hAdd] at this; cases this
              have hne2_1a0 : r2.offset ≠ 0x1a0 := fun he => by
                have := (hwf2.2.1 he).1; rw [hAdd] at this; cases this
              have hr2 : splitMemcpyReloc r2 = r2 := by
                unfold splitMemcpyReloc; simp [hne2_138, hne2_1a0]
              simp [hr1, hr2]
            · have hAddF : (r2.kind == .addLo12) = false := beq_false_of_ne hAdd
              simp only [Option.map_some, splitMemcpyReloc_kind, hAddF, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
          · have hAdrpT : (r1.kind != .adrpHi21) = true := bne_iff_ne.mpr hAdrp
            simp only [Option.map_some, splitMemcpyReloc_kind, hAdrpT, ↓reduceIte]

private theorem libc_sigaction_resolveTarget_mask (pl : LinkPlacement) {r : RelocSite}
    (hr : r ∈ libc_sigactionAtom.relocs) :
    (libcSigactionMaskPl pl).resolveTarget r.target r.addend = pl.resolveTarget r.target r.addend := by
  have hwf := libc_sigactionAtom_relocs_wf r hr
  have ⟨hne1, hne2, hne3, hne4⟩ := hwf.2.2.2.1
  unfold LinkPlacement.resolveTarget LinkPlacement.targetBase libcSigactionMaskPl
  cases ht : r.target with
  | atom _ _ => rfl
  | sym name isWeak =>
      simp only []
      have hn1 : (name == "__memcpy_138") = false := by
        cases h : (name == "__memcpy_138") with
        | false => rfl
        | true =>
            have heq : name = "__memcpy_138" := beq_iff_eq.mp h
            subst heq
            cases isWeak
            · exact absurd ht hne1
            · exact absurd ht hne3
      have hn2 : (name == "__memcpy_1a0") = false := by
        cases h : (name == "__memcpy_1a0") with
        | false => rfl
        | true =>
            have heq : name = "__memcpy_1a0" := beq_iff_eq.mp h
            subst heq
            cases isWeak
            · exact absurd ht hne2
            · exact absurd ht hne4
      simp [hn1, hn2]

private theorem libc_sigaction_singleReloc_mask (pl : LinkPlacement) (pc : BitVec 64) (off : Nat)
    (w0 wElf0 : BitVec 32) {r : RelocSite} (hr : relocSiteAt libc_sigactionAtom.relocs off = some r) :
    singleRelocRealizesWord libc_sigactionAtom.id pl pc off w0 wElf0 r =
      singleRelocRealizesWord libc_sigactionAtom.id (libcSigactionMaskPl pl) pc off w0 wElf0
        (splitMemcpyReloc r) := by
  have ⟨hmem, hoff⟩ := relocSiteAt_some hr
  have hwf := libc_sigactionAtom_relocs_wf r hmem
  by_cases h138 : r.offset = 0x138
  · obtain ⟨hkind, htgt, hadd⟩ := hwf.1 h138
    subst hoff
    simp [splitMemcpyReloc, h138, singleRelocRealizesWord, hkind, htgt, hadd, libcSigactionMaskPl,
      LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  · by_cases h1a0 : r.offset = 0x1a0
    · obtain ⟨hkind, htgt, hadd⟩ := hwf.2.1 h1a0
      subst hoff
      simp [splitMemcpyReloc, h1a0, singleRelocRealizesWord, hkind, htgt, hadd, libcSigactionMaskPl,
        LinkPlacement.isUndefWeakTarget, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
    · have hsr : splitMemcpyReloc r = r := by
        unfold splitMemcpyReloc; simp [h138, h1a0]
      rw [hsr]
      have hres := libc_sigaction_resolveTarget_mask pl hmem
      have hweak : (libcSigactionMaskPl pl).isUndefWeakTarget r.target =
          pl.isUndefWeakTarget r.target := by
        unfold LinkPlacement.isUndefWeakTarget libcSigactionMaskPl; cases r.target <;> rfl
      have hven : (libcSigactionMaskPl pl).veneerAt libc_sigactionAtom.id off =
          pl.veneerAt libc_sigactionAtom.id off := by
        subst hoff
        simp [libcSigactionMaskPl, h138, h1a0]
      unfold singleRelocRealizesWord
      rcases hwf.2.2.2.2.2 with hk | hk | hk | hk | hk
      · rw [hk]; simp only [hres, hweak, hven]
      · rw [hk]; simp only [hres]
      · rw [hk]; simp only [hres]
      · rw [hk]; simp only [hres]
      · rw [hk]; simp only [hres]

private theorem libc_sigaction_realizesWords_mask (pl : LinkPlacement) (base : BitVec 64) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords libc_sigactionAtom pl base n off atomRest sliceRest =
        codeAtomRealizesWords libcSigactionSplitAtom (libcSigactionMaskPl pl) base n off atomRest sliceRest
  | 0, _, _, _ => rfl
  | 1, off, atomRest, sliceRest => by
      simp only [codeAtomRealizesWords, libcSigactionSplitAtom, relocSiteAt_map_split]
      cases h : relocSiteAt libc_sigactionAtom.relocs off with
      | none => rfl
      | some r => exact libc_sigaction_singleReloc_mask pl _ off _ _ h
  | k' + 2, off, atomRest, sliceRest => by
      have ⟨hg1, hg2, ht1, ht2⟩ := libc_sigaction_noGotTls off
      have hadrp := libc_sigaction_adrpAdd_eq off
      simp only [codeAtomRealizesWords, hadrp]
      cases hpair : relaxableAdrpAddAt libc_sigactionAtom off with
      | some p =>
          rcases p with ⟨rd, r1⟩
          have hr1_mem : r1 ∈ libc_sigactionAtom.relocs := by
            unfold relaxableAdrpAddAt at hpair
            cases hr1 : relocSiteAt libc_sigactionAtom.relocs off with
            | none => simp [hr1] at hpair
            | some x =>
                rw [hr1] at hpair
                cases hr2 : relocSiteAt libc_sigactionAtom.relocs (off + 4) with
                | none => simp [hr2] at hpair
                | some y =>
                    rw [hr2] at hpair
                    simp only [] at hpair
                    split at hpair
                    · simp at hpair
                    · split at hpair
                      · simp only [Option.some.injEq, Prod.mk.injEq] at hpair
                        rcases hpair with ⟨_, rfl⟩
                        exact (relocSiteAt_some hr1).1
                      · simp at hpair
          have hres := libc_sigaction_resolveTarget_mask pl hr1_mem
          simp only [hres]
          congr 1
          exact libc_sigaction_realizesWords_mask pl base k' (off + 8) _ _
      | none =>
          simp only [hg1, hg2, ht1, ht2]
          congr 1
          · simp only [libcSigactionSplitAtom, relocSiteAt_map_split]
            cases h : relocSiteAt libc_sigactionAtom.relocs off with
            | none => rfl
            | some r => exact libc_sigaction_singleReloc_mask pl _ off _ _ h
          · exact libc_sigaction_realizesWords_mask pl base (k' + 1) (off + 4) _ _

private theorem libc_sigaction_codeAtom_mask (pl : LinkPlacement) :
    CodeAtomLoaded libc_sigactionAtom pl ⊢
      CodeAtomLoaded libcSigactionSplitAtom (libcSigactionMaskPl pl) := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.refl _)
  unfold codeAtomRealizesSlice at hreal ⊢
  have h1 : libcSigactionSplitAtom.bytes = libc_sigactionAtom.bytes := rfl
  have h2 : (libcSigactionMaskPl pl).atomAddr libcSigactionSplitAtom.id =
      pl.atomAddr libc_sigactionAtom.id := rfl
  have h3 : libcSigactionSplitAtom.align = libc_sigactionAtom.align := rfl
  have h4 : ∀ (rs : List RelocSite) (len : Nat),
      (rs.map splitMemcpyReloc).all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) =
      rs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ len)) := by
    intro rs len
    induction rs with
    | nil => rfl
    | cons r rest ih => simp only [List.map_cons, List.all_cons, splitMemcpyReloc_offset, ih]
  have h4' : (libcSigactionSplitAtom.relocs.all fun r =>
        r.offset % 4 == 0 && decide (r.offset + 4 ≤ libc_sigactionAtom.bytes.length)) =
      (libc_sigactionAtom.relocs.all fun r =>
        r.offset % 4 == 0 && decide (r.offset + 4 ≤ libc_sigactionAtom.bytes.length)) :=
    h4 libc_sigactionAtom.relocs libc_sigactionAtom.bytes.length
  simp only [h1, h2, h3, h4', ← libc_sigaction_realizesWords_mask]
  exact hreal

private theorem libc_sigaction_veneers_mask (pl : LinkPlacement)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none) :
    emp ⊢ AtomVeneersLoaded libcSigactionSplitAtom (libcSigactionMaskPl pl) := by
  refine atomVeneersLoaded_of_relocs fun r hr hkind => ?_
  simp only [libcSigactionSplitAtom, List.mem_map] at hr
  rcases hr with ⟨r0, hr0, rfl⟩
  have hwf := libc_sigactionAtom_relocs_wf r0 hr0
  have hkind0 : r0.kind = .call26 ∨ r0.kind = .jump26 := by
    rw [← splitMemcpyReloc_kind r0]; exact hkind
  rw [splitMemcpyReloc_offset]
  rcases hwf.2.2.1 hkind0 with h138 | h170 | h1a0
  · simp [libcSigactionMaskPl, libcSigactionSplitAtom, h138]
  · simp [libcSigactionMaskPl, libcSigactionSplitAtom, h170, hven_170]
  · simp [libcSigactionMaskPl, libcSigactionSplitAtom, h1a0]

/-! ## 3. Placement-Generic L0 → L1 → L2 Lowering Theorem -/

public section

/-- Placement-generic cyclic V4 lowering theorem (L0 → L1 → L2) for `libc_sigactionAtom`
    (`112`-byte frame + `32`-byte callee stack = `144`-byte `stackNeed`), exposing
    `MuslFrameChunksAbLayout 112 144 libcSigactionChunks` and requiring only `hven_170`
    (the two `memcpy` call sites at `+0x138` and `+0x1a0` are split onto distinct symbols
    so callers on paths that skip either site need not provide its veneer hypothesis). -/
theorem libc_sigaction_lower_l2 {onExit : ProcessOutcome → Prop}
    (pl : LinkPlacement) (ctx : SepProp) [SepPersistent ctx] (envCtx : Arm64EnvCtx)
    (hCode : ctx ⊢ CodeAtomLoaded libc_sigactionAtom pl)
    (hven_170 : pl.veneerAt libc_sigactionAtom.id 0x170 = none)
    (hCallMemcpy138 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 1 7 spec →
      ctx ⊢ FnSpecAt onExit ((pl.veneerAt libc_sigactionAtom.id 0x138).getD (pl.symAddr "memcpy"))
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hCallRet : ∀ (spec : V4CallSpec SepProp), envCtx.calls 2 3 spec →
      ctx ⊢ FnSpecAt onExit (pl.symAddr "__syscall_ret")
        (V4CallSpec.toCallSpec (CallSig.c 1 1 32 .sysv) spec))
    (hCallMemcpy1a0 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 3 7 spec →
      ctx ⊢ FnSpecAt onExit ((pl.veneerAt libc_sigactionAtom.id 0x1a0).getD (pl.symAddr "memcpy"))
        (V4CallSpec.toCallSpec (CallSig.c 3 1 0 .sysv) spec))
    (hSym10 : envCtx.symAddr 10 = pl.atomAddr handler_setAtom.id)
    (hSym11 : envCtx.symAddr 11 = pl.symAddr "__libc" + 1#64)
    (hSym12 : envCtx.symAddr 12 = pl.atomAddr unmask_doneAtom.id)
    (hSym13 : envCtx.symAddr 13 = pl.symAddr "__eintr_valid_flag")
    (hSym14 : envCtx.symAddr 14 = pl.symAddr "__restore")
    (hSym15 : envCtx.symAddr 15 = pl.symAddr "__restore_rt")
    (hSvc20 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 20 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64), pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
                [.int .w64 r]))
    (hSvc21 : ∀ (spec : V4CallSpec SepProp), envCtx.calls 21 1 spec →
      ∀ (pc0 : BitVec 64) (rb : MachineRegs) (tp0 : BitVec 64), pc0.toNat % 4 = 0 →
        Reaches onExit pc0
          (ctx ∗ codeAt pc0 (leBytes32 AtomSep.svc0InstrWord) ∗
            regsOwn rb ∗ tpidrOwn .discarded tp0 ∗
            spec.pre ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb)))
          (fun pc' => ⌜pc' = pc0 + 4#64⌝ ∗ tpidrOwn .discarded tp0 ∗
            ∃ₛ r : BitVec 64, regsOwn { rb with x0 := r } ∗
              spec.post ([.x 8, .x 0, .x 1, .x 2, .x 3].map (Arm64Loc.readMachineRegs rb))
                [.int .w64 r])) :
    Arm64AbiLowerSoundTermTpidrWith onExit (pl.atomAddr libc_sigactionAtom.id) ctx envCtx
      cc3_1 144 .sysv (MuslFrameChunksAbLayout 112 144 libcSigactionChunks) libcSigaction_l2 := by
  have hCodeM : ctx ⊢ CodeAtomLoaded libcSigactionSplitAtom (libcSigactionMaskPl pl) :=
    Entails.trans hCode (libc_sigaction_codeAtom_mask pl)
  have hVenM : ctx ⊢ AtomVeneersLoaded libcSigactionSplitAtom (libcSigactionMaskPl pl) :=
    Entails.trans (by sep_cancel : ctx ⊢ emp) (libc_sigaction_veneers_mask pl hven_170)
  have hLower1 : Arm64AbiLowerSoundTermTpidrWith onExit
      ((libcSigactionMaskPl pl).atomAddr libcSigactionSplitAtom.id) ctx envCtx
      cc3_1 144 .sysv (MuslFrameChunksAbLayout 112 144 libcSigactionChunks) libcSigaction_l1 :=
    muslAtomBridge_abiLowerSoundTermTpidrWith onExit libcSigactionSplitAtom (libcSigactionMaskPl pl)
      ctx muslCcTable cc3_1 libcSigaction_hints libcSigaction_l1 envCtx 32 (fun d => d.stackNeed)
      rfl (fun _ h => h) hCodeM hVenM libcSigaction_cert1
      (by
        intro d hd
        simp only [libcSigaction_hints, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl <;> decide)
      (by
        intro desc calleeCc sig spec hMem hCc hSig hCall
        simp only [libcSigaction_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl
        · simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
          rw [callConvToCallSig?_cc3_1] at hSig
          injection hSig with hSigEq; subst hSigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl]
              using hCallMemcpy138 spec hCall⟩
        · simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
          rw [callConvToCallSig?_cc1_1] at hSig
          injection hSig with hSigEq; subst hSigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl]
              using hCallRet spec hCall⟩
        · simp only [muslCcTable, Option.some.injEq] at hCc; subst hCc
          rw [callConvToCallSig?_cc3_1] at hSig
          injection hSig with hSigEq; subst hSigEq
          exact ⟨rfl, by
            simpa [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl]
              using hCallMemcpy1a0 spec hCall⟩)
      (hStackBound := by decide)
      (hDataRefs := by
        intro desc hMem
        simp only [libcSigaction_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl, hSym10]; rfl
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl, hSym11]
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl, hSym12]; rfl
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl, hSym13]
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl, hSym14]
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, libcSigactionMaskPl, hSym15])
      (hSvcCalls := by
        intro desc spec hMem _ hCall pc0 rb tp0 hAl
        simp only [libcSigaction_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl
        · exact hSvc20 spec hCall pc0 rb tp0 hAl
        · exact hSvc21 spec hCall pc0 rb tp0 hAl)
      (hSvcExiting := by
        intro desc _ hMem hExit
        simp only [libcSigaction_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> cases hExit)
  have hRef : FnRefinesTerm arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      libcSigaction_l2 libcSigaction_l1 :=
    checkRaise_sound_term arm64V4Arch .erased ctx (inferInstance : SepPersistent ctx)
      libcSigaction_l1 libcSigaction_l2 L2Hints.default
      (by simp [RodataCtxOk, L2Hints.default])
      (by simp [RawTableConsistent, rawTableLookup, L2Hints.default])
      libcSigaction_cert2
  exact Arm64AbiLowerSoundTermTpidrWith.of_refines (fnLo := libcSigaction_l1)
    rfl (Entails.refl _) hRef hLower1

end -- public section

end VerifiedLibraries.MuslRust.V4
