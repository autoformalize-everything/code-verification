/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib

/-!
# Placement-Aware `CodeAtomLoaded` & `RODataAtomLoaded` Transfer (`AtomTransfer`)

Transfers `CodeAtomLoaded` and `RODataAtomLoaded` across `(a1, pl1)` and `(a2, pl2)`
whenever bases, bytes, alignments, and resolved relocations match (`relocsEquivAtPl`,
`dataRelocsEquivAtPl`).
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.AtomTransfer

open AtomSep (
  Entails SepProp sepExists_elim sepExists_intro pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  AtomId CodeAtom CodeAtomLoaded LinkPlacement ObjDataAtom RODataAtomLoaded
  RelocSite codeAtomRealizesSlice codeAtomRealizesWords dataAtomRealizesBytes
  dataAtomRealizesSlice relocSiteAt relaxableAdrpAddAt relaxableGotPairAt
  relaxableTlsIePairAt singleRelocRealizesWord
)

/-- Check that two relocation tables agree on offsets, kinds, addends, resolved
target/GOT/weak/veneer addresses under `(pl1, id1)` vs `(pl2, id2)`, and
pairwise target equality (preserving `ld.lld` relaxable-pair detection). -/
def relocsEquivAtPl (pl1 pl2 : LinkPlacement) (id1 id2 : AtomId)
    (rs1 rs2 : List RelocSite) : Bool :=
  (rs1.length == rs2.length) &&
  ((rs1.zip rs2).all fun (r1, r2) =>
    r1.offset == r2.offset && r1.kind == r2.kind && r1.addend == r2.addend &&
    pl1.targetBase r1.target == pl2.targetBase r2.target &&
    pl1.gotSlot r1.target == pl2.gotSlot r2.target &&
    pl1.isUndefWeakTarget r1.target == pl2.isUndefWeakTarget r2.target &&
    pl1.veneerAt id1 r1.offset == pl2.veneerAt id2 r2.offset) &&
  ((rs1.zip rs2).all fun (a1, a2) =>
    (rs1.zip rs2).all fun (b1, b2) => (a1.target == b1.target) == (a2.target == b2.target))

private theorem relocSiteAt_zip_iff :
    ∀ {rs1 rs2 : List RelocSite},
      rs1.length = rs2.length → (∀ p ∈ rs1.zip rs2, p.1.offset = p.2.offset) →
      ∀ (off : Nat),
        (relocSiteAt rs1 off = none ∧ relocSiteAt rs2 off = none) ∨
        (∃ r1 r2, relocSiteAt rs1 off = some r1 ∧ relocSiteAt rs2 off = some r2 ∧
          (r1, r2) ∈ rs1.zip rs2)
  | [], [], _, _, _ => .inl ⟨rfl, rfl⟩
  | r1 :: t1, r2 :: t2, hlen, hoff, off => by
    have h1 : r1.offset = r2.offset := hoff (r1, r2) (by simp)
    unfold relocSiteAt; simp only [List.find?_cons, h1]
    cases (r2.offset == off) with
    | true => exact .inr ⟨r1, r2, rfl, rfl, by simp⟩
    | false =>
      rcases relocSiteAt_zip_iff (by simpa using hlen) (fun p hp => hoff p (by simp [hp])) off with
        ⟨hn1, hn2⟩ | ⟨x1, x2, hx1, hx2, hmem⟩
      · exact .inl ⟨hn1, hn2⟩
      · exact .inr ⟨x1, x2, hx1, hx2, by simp [hmem]⟩

private theorem codeAtomRealizesWords_congr {a1 a2 : CodeAtom} {pl1 pl2 : LinkPlacement}
    {base : BitVec 64} (hbytes : a1.bytes = a2.bytes)
    (heq : relocsEquivAtPl pl1 pl2 a1.id a2.id a1.relocs a2.relocs = true) :
    ∀ (n off : Nat) (atomRest sliceRest : List (BitVec 8)),
      codeAtomRealizesWords a1 pl1 base n off atomRest sliceRest =
      codeAtomRealizesWords a2 pl2 base n off atomRest sliceRest := by
  unfold relocsEquivAtPl at heq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at heq
  rcases heq with ⟨⟨hlen, hpt⟩, hpair⟩
  have hoff : ∀ p ∈ a1.relocs.zip a2.relocs, p.1.offset = p.2.offset :=
    fun p hp => (hpt p hp).1.1.1.1.1.1
  have hsingle : ∀ off pc w0 wElf,
      (match relocSiteAt a1.relocs off with
       | none => wElf == w0 | some r => singleRelocRealizesWord a1.id pl1 pc off w0 wElf r) =
      (match relocSiteAt a2.relocs off with
       | none => wElf == w0 | some r => singleRelocRealizesWord a2.id pl2 pc off w0 wElf r) := by
    intro off pc w0 wElf
    rcases relocSiteAt_zip_iff hlen hoff off with ⟨hn1, hn2⟩ | ⟨r1, r2, hr1, hr2, hmem⟩
    · rw [hn1, hn2]
    · rw [hr1, hr2]
      have hp := hpt (r1, r2) hmem; dsimp only at hp
      rcases hp with ⟨⟨⟨⟨⟨⟨ho, hk⟩, ha⟩, htb⟩, hgot⟩, hwk⟩, hven⟩
      have hoffEq : r1.offset = off :=
        beq_iff_eq.mp (List.find?_some (p := fun r : RelocSite => r.offset == off) hr1)
      rw [← ho, hoffEq] at hven; dsimp only
      unfold singleRelocRealizesWord LinkPlacement.resolveTarget
      rw [hk, ha, htb, hgot, hwk, hven]
  have hrelax : ∀ (f : CodeAtom → Nat → Option (BitVec 32 × RelocSite)),
      (f = relaxableAdrpAddAt ∨ f = relaxableGotPairAt ∨ f = relaxableTlsIePairAt) →
      ∀ off, (f a1 off = none ∧ f a2 off = none) ∨
        (∃ rd r1 r2, f a1 off = some (rd, r1) ∧ f a2 off = some (rd, r2) ∧
          pl1.resolveTarget r1.target r1.addend = pl2.resolveTarget r2.target r2.addend ∧
          pl1.targetBase r1.target = pl2.targetBase r2.target ∧
          pl1.gotSlot r1.target = pl2.gotSlot r2.target) := by
    intro f hf off
    rcases hf with rfl | rfl | rfl <;> (
      first | unfold relaxableAdrpAddAt | unfold relaxableGotPairAt | unfold relaxableTlsIePairAt
      rcases relocSiteAt_zip_iff hlen hoff off with ⟨hn1, hn2⟩ | ⟨r1, s1, hr1, hs1, hm1⟩
      · rw [hn1, hn2]; exact .inl ⟨rfl, rfl⟩
      · rw [hr1, hs1]; dsimp only
        have hp1 := hpt (r1, s1) hm1; dsimp only at hp1
        rcases hp1 with ⟨⟨⟨⟨⟨⟨_, hk1⟩, ha1⟩, htb1⟩, hgot1⟩, _⟩, _⟩
        rw [hk1]; try rw [ha1]
        split
        · exact .inl ⟨rfl, rfl⟩
        · rcases relocSiteAt_zip_iff hlen hoff (off + 4) with ⟨hn3, hn4⟩ | ⟨r2, s2, hr2, hs2, hm2⟩
          · rw [hn3, hn4]; exact .inl ⟨rfl, rfl⟩
          · rw [hr2, hs2, hbytes]; dsimp only
            have hp2 := hpt (r2, s2) hm2; dsimp only at hp2
            rcases hp2 with ⟨⟨⟨⟨⟨⟨_, hk2⟩, ha2⟩, _⟩, _⟩, _⟩, _⟩
            rw [hk2, ha2, hpair (r1, s1) hm1 (r2, s2) hm2]; try rw [ha1]
            split
            · exact .inr ⟨_, r1, s1, rfl, rfl,
                by unfold LinkPlacement.resolveTarget; rw [ha1, htb1], htb1, hgot1⟩
            · exact .inl ⟨rfl, rfl⟩)
  have hadrp := hrelax relaxableAdrpAddAt (.inl rfl)
  have hgotp := hrelax relaxableGotPairAt (.inr (.inl rfl))
  have htlsp := hrelax relaxableTlsIePairAt (.inr (.inr rfl))
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro off atomRest sliceRest
    match n with
    | 0 => rfl
    | 1 => unfold codeAtomRealizesWords; exact hsingle off _ _ _
    | k' + 2 =>
      unfold codeAtomRealizesWords
      rcases hadrp off with ⟨ha1, ha2⟩ | ⟨_, _, _, ha1, ha2, hres, _, _⟩
      · rw [ha1, ha2]; dsimp only
        rcases hgotp off with ⟨hg1, hg2⟩ | ⟨_, _, _, hg1, hg2, _, htb, hgot⟩
        · rw [hg1, hg2]; dsimp only
          rcases htlsp off with ⟨ht1, ht2⟩ | ⟨_, _, _, ht1, ht2, _, htb, hgot⟩
          · rw [ht1, ht2]; dsimp only
            exact congr (congrArg Bool.and (hsingle off _ _ _)) (ih (k' + 1) (by omega) _ _ _)
          · rw [ht1, ht2]; dsimp only; rw [htb, hgot, ih k' (by omega)]
        · rw [hg1, hg2]; dsimp only; rw [htb, hgot, ih k' (by omega)]
      · rw [ha1, ha2]; dsimp only; rw [hres, ih k' (by omega)]

/-- Transfer `CodeAtomLoaded a1 pl1` onto `CodeAtomLoaded a2 pl2` whenever their
bases, bytes, alignments, and resolved relocations match. -/
theorem codeAtomLoaded_transfer_relocs {a1 a2 : CodeAtom} {pl1 pl2 : LinkPlacement}
    (hbase : pl1.atomAddr a1.id = pl2.atomAddr a2.id) (hbytes : a1.bytes = a2.bytes)
    (halign : a1.align = a2.align)
    (hrel : relocsEquivAtPl pl1 pl2 a1.id a2.id a1.relocs a2.relocs = true) :
    CodeAtomLoaded a1 pl1 ⊢ CodeAtomLoaded a2 pl2 := by
  unfold CodeAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.of_eq (by rw [hbase]))
  have hall : a1.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a1.bytes.length)) =
      a2.relocs.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) := by
    unfold relocsEquivAtPl at hrel
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrel
    rcases hrel with ⟨⟨hlen, hpt⟩, _⟩; rw [hbytes]
    let rec go : ∀ (l1 l2 : List RelocSite), l1.length = l2.length →
        (∀ p ∈ l1.zip l2, p.1.offset = p.2.offset) →
        l1.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length)) =
        l2.all (fun r => r.offset % 4 == 0 && decide (r.offset + 4 ≤ a2.bytes.length))
      | [], [], _, _ => rfl
      | x :: xs, y :: ys, hl, hp => by
        have hxy : x.offset = y.offset := hp (x, y) (by simp)
        simp only [List.all_cons, hxy]
        rw [go xs ys (by simpa using hl) (fun p h => hp p (by simp [h]))]
    exact go a1.relocs a2.relocs hlen fun p hp => (hpt p hp).1.1.1.1.1.1
  unfold codeAtomRealizesSlice at hreal ⊢; dsimp only at hreal ⊢
  rw [← hbase, ← halign, ← hall, ← hbytes, ← codeAtomRealizesWords_congr hbytes hrel]; exact hreal

/-- Computable check that two data relocation lists match entry-for-entry in
offset, kind, and resolved target under `pl1` and `pl2`. -/
def dataRelocsEquivAtPl (pl1 pl2 : LinkPlacement) (rs1 rs2 : List RelocSite) : Bool :=
  rs1.length == rs2.length &&
  (rs1.zip rs2).all fun (r1, r2) =>
    r1.offset == r2.offset && r1.kind == r2.kind &&
    pl1.resolveTarget r1.target r1.addend == pl2.resolveTarget r2.target r2.addend

private theorem dataAtomRealizesBytes_congr_relocs {a1 a2 : ObjDataAtom}
    {pl1 pl2 : LinkPlacement} {base : BitVec 64} (hsize : a1.size = a2.size)
    (hrel : dataRelocsEquivAtPl pl1 pl2 a1.relocs a2.relocs = true) :
    ∀ (fuel off : Nat) (atomRest sliceRest : List (BitVec 8)),
      dataAtomRealizesBytes a1 pl1 base fuel off atomRest sliceRest =
      dataAtomRealizesBytes a2 pl2 base fuel off atomRest sliceRest
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsize]
  | fuel + 1, off, atomRest, sliceRest => by
    unfold dataAtomRealizesBytes; rw [hsize]; split
    · rfl
    · unfold dataRelocsEquivAtPl at hrel
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hrel
      rcases relocSiteAt_zip_iff hrel.1 (fun p hp => (hrel.2 p hp).1.1) off with
        ⟨hn1, hn2⟩ | ⟨r1, r2, hs1, hs2, hmem⟩
      · rw [hn1, hn2]; dsimp only; rw [dataAtomRealizesBytes_congr_relocs hsize (by
          unfold dataRelocsEquivAtPl; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
          exact hrel) fuel]
      · rw [hs1, hs2]; dsimp only
        have hm := hrel.2 (r1, r2) hmem; dsimp only at hm
        rw [hm.1.2, hm.2]
        cases r2.kind <;> simp only [dataAtomRealizesBytes_congr_relocs hsize (by
          unfold dataRelocsEquivAtPl; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
          exact hrel) fuel]

/-- Transfer `RODataAtomLoaded a1 pl1` onto `RODataAtomLoaded a2 pl2` whenever
their bases, bytes, alignments, sizes, and resolved data relocations match. -/
theorem roDataAtomLoaded_transfer_relocs {a1 a2 : ObjDataAtom} {pl1 pl2 : LinkPlacement}
    (hbase : pl1.atomAddr a1.id = pl2.atomAddr a2.id) (hbytes : a1.bytes = a2.bytes)
    (halign : a1.align = a2.align) (hsize : a1.size = a2.size)
    (hrel : dataRelocsEquivAtPl pl1 pl2 a1.relocs a2.relocs = true) :
    RODataAtomLoaded a1 pl1 ⊢ RODataAtomLoaded a2 pl2 := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  refine Entails.trans ?_ (sepExists_intro _ slice)
  refine pure_sepConj_intro_left ?_ (Entails.of_eq (by rw [hbase]))
  unfold dataAtomRealizesSlice at hreal ⊢; dsimp only at hreal ⊢
  rw [← hbase, ← hbytes, ← halign, ← hsize, ← dataAtomRealizesBytes_congr_relocs hsize hrel]
  exact hreal

end BugInjection.Proofs.Computational.Tier1a.AtomTransfer
