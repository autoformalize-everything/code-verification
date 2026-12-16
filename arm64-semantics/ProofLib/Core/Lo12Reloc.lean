/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
public import ProofLib.BV.MemEval

/-!
# Standalone Single-Relocation & `:lo12:` Memory Steppers (`ProofLib.Core.Lo12Reloc`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Proof`, zero `Iris` / `Model`
  imports).
- **Purpose**: Provides the standalone single-relocation combinator (`with_atom_singleReloc`),
  computable `:lo12:` load/store decoding (`lo12RelocScale?`, `decodeLo12MemWord?`,
  `decode_lo12MemWord_of_decodeLo12MemWord?`, `singleRelocProp_lo12`), and relocated memory load/store
  `Reaches` steppers (`step_atom_ldstLo12_*`) without depending on the symbolic execution tactic
  engine (`ProofLib.SymExec.Stepper`).
-/

public section

set_option autoImplicit false

namespace AtomSep

open Arm64 Arm64.Obj Arm64.Process

/-- Extract the realized relocated 32-bit instruction word and 4-byte PC alignment at a standalone
    single-relocation site of a loaded `CodeAtom`. -/
theorem with_atom_singleReloc {onExit : ProcessOutcome → Prop}
    {ctx Q : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off : Nat} {r : ObjLink.RelocSite} {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hnot_pair : isStandaloneRelocOffset atom off = true)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hk : ∀ wElf : BitVec 32,
      ObjLink.SingleRelocProp atom.id pl (pl.atomAddr atom.id + BitVec.ofNat 64 off) off
        (Arm64.word32OfBytesLE atom.bytes off) wElf r →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 wElf) ∗ ctx) ∗ Q)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ Q) post := by
  let pc := pl.atomAddr atom.id + BitVec.ofNat 64 off
  let w0 := Arm64.word32OfBytesLE atom.bytes off
  have hsingle := Entails.trans hctx (codeAtomLoaded_word_singleReloc hrel hnot_pair halign_atom)
  have hdup : (ctx ∗ Q) ⊢
      (((∃ₛ wElf, ⌜ObjLink.SingleRelocProp atom.id pl pc off w0 wElf r ∧ pc.toNat % 4 = 0⌝ ∗
          codeAt pc (Arm64.leBytes32 wElf)) ∗ ctx) ∗ Q) := by
    refine Entails.trans (sepConj_mono_left Q (Entails.of_eq (pers_dup ctx))) ?_
    exact sepConj_mono_left Q (sepConj_mono_left ctx hsingle)
  refine Reaches.mono_pre hdup ?_
  rw [sepExists_sepConj_left, sepExists_sepConj_left]
  refine Reaches.exists_left fun wElf => ?_
  have hpure :
      (((⌜ObjLink.SingleRelocProp atom.id pl pc off w0 wElf r ∧ pc.toNat % 4 = 0⌝ ∗
          codeAt pc (Arm64.leBytes32 wElf)) ∗ ctx) ∗ Q) ⊢
        ⌜ObjLink.SingleRelocProp atom.id pl pc off w0 wElf r ∧ pc.toNat % 4 = 0⌝ :=
    Entails.trans (sepConj_elim_left _ Q)
      (Entails.trans (sepConj_elim_left _ ctx) (sepConj_elim_left _ _))
  refine Reaches.assert_pure hpure fun ⟨hprop, halign⟩ => ?_
  have hdrop_pure :
      (((⌜ObjLink.SingleRelocProp atom.id pl pc off w0 wElf r ∧ pc.toNat % 4 = 0⌝ ∗
          codeAt pc (Arm64.leBytes32 wElf)) ∗ ctx) ∗ Q) ⊢
        ((codeAt pc (Arm64.leBytes32 wElf) ∗ ctx) ∗ Q) :=
    sepConj_mono_left Q (sepConj_mono_left ctx (sepConj_elim_right _ _))
  exact Reaches.mono_pre hdrop_pure (hk wElf hprop halign)

/-- Scale (`0..4`) of an unsigned-offset `:lo12:` memory load/store relocation kind. -/
@[expose] def lo12RelocScale? : Arm64.Obj.RelocKind → Option Nat
  | .ldst8Lo12   => some 0
  | .ldst16Lo12  => some 1
  | .ldst32Lo12  => some 2
  | .ldst64Lo12  => some 3
  | .ldst128Lo12 => some 4
  | _            => none

/-- Computable symbolic instruction decoder for any GPR or SIMD `:lo12:` load/store template word
    `w0` at scale `scale` (`0..4`) targeting `target` (never branching on `target`, so it reduces
    by `rfl` on concrete `(scale, w0)` even when `target` is completely symbolic). -/
@[expose] def decodeLo12MemWord? (scale : Nat) (w0 : BitVec 32) (target : BitVec 64) :
    Option Arm64.Instr :=
  let hdr := w0 &&& 0xffc00000#32
  let addr := Arm64.AddrMode.Offset
    (Arm64.Reg.fromSPBits (w0.extractLsb' 5 5)) (target &&& 0xfff#64)
  if hdr &&& 0x3f000000#32 == 0x39000000#32 then
    if (hdr.extractLsb' 30 2).toNat == scale && !(hdr == 0xf9800000#32) then
      Arm64.mkLoadStoreInst scale (hdr.extractLsb' 22 2).toNat
        (Arm64.Reg.fromZRBits (w0.extractLsb' 0 5)) addr
    else none
  else if hdr &&& 0x3f000000#32 == 0x3d000000#32 then
    match Arm64.decodeSimdLoadStoreType
        (hdr.extractLsb' 30 2).toNat (hdr.extractLsb' 22 2).toNat with
    | some (isLoad, sz, sc) =>
      if sc == scale then
        if isLoad then some (.ldrSimd sz (w0.extractLsb' 0 5) addr)
        else some (.strSimd sz (w0.extractLsb' 0 5) addr)
      else none
    | none => none
  else none

theorem decode_lo12MemWord_of_decodeLo12MemWord? {scale : Nat} {w0 : BitVec 32} {target : BitVec 64}
    {inst : Arm64.Instr}
    (hdec : decodeLo12MemWord? scale w0 target = some inst)
    (hal : scale = 0 ∨ Arm64.Obj.Lo12Aligned scale target) :
    Arm64.decode (Arm64.Obj.lo12Word scale w0 target) = some inst := by
  unfold decodeLo12MemWord? at hdec
  dsimp only at hdec
  by_cases h39 : ((w0 &&& 0xffc00000#32) &&& 0x3f000000#32 == 0x39000000#32) = true
  · simp only [h39, ↓reduceIte] at hdec
    by_cases hcond :
        (((w0 &&& 0xffc00000#32).extractLsb' 30 2).toNat == scale &&
          !((w0 &&& 0xffc00000#32) == 0xf9800000#32)) = true
    · simp only [hcond, ↓reduceIte] at hdec
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hcond
      rw [decode_ldstLo12Word (hdr := w0 &&& 0xffc00000#32) rfl hal hcond.1 rfl
            (beq_iff_eq.mp h39) hcond.2]
      exact hdec
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hdec
      cases hdec
  · simp only [h39, Bool.false_eq_true, ↓reduceIte] at hdec
    by_cases h3d : ((w0 &&& 0xffc00000#32) &&& 0x3f000000#32 == 0x3d000000#32) = true
    · simp only [h3d, ↓reduceIte] at hdec
      cases hty : Arm64.decodeSimdLoadStoreType
          ((w0 &&& 0xffc00000#32).extractLsb' 30 2).toNat
          ((w0 &&& 0xffc00000#32).extractLsb' 22 2).toNat with
      | none =>
        rw [hty] at hdec
        cases hdec
      | some triple =>
        rcases triple with ⟨isLoad, sz, sc⟩
        rw [hty] at hdec
        dsimp only at hdec
        by_cases hsc : (sc == scale) = true
        · simp only [hsc, ↓reduceIte] at hdec
          have hsc_eq : sc = scale := beq_iff_eq.mp hsc
          subst hsc_eq
          rw [decode_simdLdstLo12Word (hdr := w0 &&& 0xffc00000#32) rfl hal
                (beq_iff_eq.mp h3d) hty]
          exact hdec
        · simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hdec
          cases hdec
    · simp only [h3d, Bool.false_eq_true, ↓reduceIte] at hdec
      cases hdec

theorem singleRelocProp_lo12 {atomId : ObjLink.AtomId} {pl : ObjLink.LinkPlacement}
    {pc : BitVec 64} {off scale : Nat} {w0 wElf : BitVec 32} {r : ObjLink.RelocSite}
    (hscale : lo12RelocScale? r.kind = some scale)
    (hprop : ObjLink.SingleRelocProp atomId pl pc off w0 wElf r) :
    (scale = 0 ∨ Arm64.Obj.Lo12Aligned scale (pl.resolveTarget r.target r.addend)) ∧
      wElf = Arm64.Obj.lo12Word scale w0 (pl.resolveTarget r.target r.addend) := by
  have hsr : ObjLink.singleRelocRealizesWord atomId pl pc off w0 wElf r = true :=
    (ObjLink.singleRelocRealizesWord_iff _ _ _ _ _ _ _).mpr hprop
  cases hk : r.kind <;> rw [hk] at hscale <;> simp [lo12RelocScale?] at hscale
  all_goals
    subst hscale
    simp only [ObjLink.singleRelocRealizesWord, hk, Bool.and_eq_true,
      ObjLink.lo12AlignedBV_iff, beq_iff_eq] at hsr
  · exact ⟨.inl rfl, hsr⟩
  · exact ⟨.inr hsr.1, hsr.2⟩
  · exact ⟨.inr hsr.1, hsr.2⟩
  · exact ⟨.inr hsr.1, hsr.2⟩
  · exact ⟨.inr hsr.1, hsr.2⟩

private theorem with_atom_ldstLo12 {onExit : ProcessOutcome → Prop}
    {ctx Q : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite} {inst : Arm64.Instr}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale)
    (halign_atom : Nat.max atom.align 4 % 4 = 0)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst)
    (hk : ∀ wElf : BitVec 32,
      ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 wElf) ∗ ctx) ⊢
        codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 wElf)) →
      (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Arm64.decode wElf = some inst →
      Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
        ((codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (Arm64.leBytes32 wElf) ∗ ctx) ∗ Q)
        post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off) (ctx ∗ Q) post := by
  have hstand : isStandaloneRelocOffset atom off = true := by
    refine isStandaloneRelocOffset_of_kind hrel ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (intro hc; rw [hc] at hscale; cases hscale)
  refine with_atom_singleReloc hctx hrel hstand halign_atom fun wElf hprop halign => ?_
  rcases singleRelocProp_lo12 hscale hprop with ⟨hal, hwElf⟩
  have hdecElf : Arm64.decode wElf = some inst := by
    rw [hwElf]
    exact decode_lo12MemWord_of_decodeLo12MemWord? hdec hal
  exact hk wElf (sepConj_elim_left _ ctx) halign hdecElf

/-- Exact-match memory load at a `:lo12:` relocated `CodeAtom` offset
    (`.ldst8Lo12` .. `.ldst128Lo12`). -/
theorem step_atom_ldstLo12_memRead {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc addr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {width : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (addr, width))
    (hlen : bs.length = width)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb bs =
      some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo addr dq bs ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr dq bs ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemRead_in_ctx hcode halign hdecElf hsp had hlen hfin
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Subslice-at-offset memory load at a `:lo12:` relocated `CodeAtom` offset. -/
theorem step_atom_ldstLo12_memRead_slice {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc base addr : BitVec 64}
    {dq : Dfrac} {fullBs : List (BitVec 8)} {offSlice width : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (had : evalMemReadAddr? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb = some (addr, width))
    (haddr : addr = base + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + width ≤ fullBs.length)
    (hfin : evalMemReadFinish? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb
      (AtomSep.Pure.readSlice fullBs offSlice width) = some (nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo base dq fullBs ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo base dq fullBs ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemRead_slice_in_ctx hcode halign hdecElf hsp had haddr hbnd hfin
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Exact-match memory store overwriting `ptsTo addr .full oldBs` at a `:lo12:` relocated offset. -/
theorem step_atom_ldstLo12_memWrite_ptsTo {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc addr : BitVec 64}
    {oldBs newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (hlen : oldBs.length = newBs.length)
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo addr .full newBs ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo addr .full oldBs ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemWrite_ptsTo_in_ctx hcode halign hdecElf hsp heval hlen
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Exact-match memory store initializing `ptsToUninit addr newBs.length` at a `:lo12:` offset. -/
theorem step_atom_ldstLo12_memWrite_uninit {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc addr : BitVec 64}
    {newBs : List (BitVec 8)}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo addr .full newBs ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit addr newBs.length ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemWrite_uninit_in_ctx hcode halign hdecElf hsp heval
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Subslice-at-offset memory store updating `ptsTo base .full fullBs` at a `:lo12:` offset. -/
theorem step_atom_ldstLo12_memWrite_slice {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc base addr : BitVec 64}
    {fullBs newBs : List (BitVec 8)} {offSlice : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + newBs.length ≤ fullBs.length)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗ ptsTo base .full (AtomSep.Pure.writeSlice fullBs offSlice newBs) ∗ R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsTo base .full fullBs ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemWrite_slice_in_ctx hcode halign hdecElf hsp heval haddr hbnd
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Interior subslice store into `ptsToUninit base totalLen` at a `:lo12:` offset. -/
theorem step_atom_ldstLo12_memWrite_uninit_slice {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc base addr : BitVec 64}
    {newBs : List (BitVec 8)} {totalLen offSlice : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + newBs.length ≤ totalLen)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗
        ptsToUninit base offSlice ∗
        ptsTo addr .full newBs ∗
        ptsToUninit (base + BitVec.ofNat 64 (offSlice + newBs.length))
          (totalLen - (offSlice + newBs.length)) ∗
        R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit base totalLen ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemWrite_uninit_slice_in_ctx hcode halign hdecElf hsp heval haddr hbnd
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Prefix (`offSlice = 0`) store into `ptsToUninit base totalLen` at a `:lo12:` offset. -/
theorem step_atom_ldstLo12_memWrite_uninit_prefix {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc base addr : BitVec 64}
    {newBs : List (BitVec 8)} {totalLen : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = base)
    (hbnd : newBs.length ≤ totalLen)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗
        ptsTo base .full newBs ∗
        ptsToUninit (base + BitVec.ofNat 64 newBs.length) (totalLen - newBs.length) ∗
        R)
      post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit base totalLen ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemWrite_uninit_prefix_in_ctx hcode halign hdecElf hsp heval haddr hbnd
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Suffix (`offSlice + newBs.length = totalLen`) store into `ptsToUninit base totalLen` at a `:lo12:` offset. -/
theorem step_atom_ldstLo12_memWrite_uninit_suffix {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc base addr : BitVec 64}
    {newBs : List (BitVec 8)} {totalLen offSlice : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = base + BitVec.ofNat 64 offSlice)
    (hbnd : offSlice + newBs.length = totalLen)
    (hcont : Reaches onExit nextPc
      (ctx ∗ regsOwn rb' ∗ ptsToUninit base offSlice ∗ ptsTo addr .full newBs ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit base totalLen ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemWrite_uninit_suffix_in_ctx hcode halign hdecElf hsp heval haddr hbnd
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

/-- Exact full-buffer (`addr = base`, `newBs.length = totalLen`) store into `ptsToUninit base totalLen`
    at a `:lo12:` offset. -/
theorem step_atom_ldstLo12_memWrite_uninit_exact {onExit : ProcessOutcome → Prop}
    {ctx R : SepProp} [SepPersistent ctx]
    {atom : ObjLink.CodeAtom} {pl : ObjLink.LinkPlacement}
    {off scale : Nat} {r : ObjLink.RelocSite}
    {inst : Instr} {rb rb' : MachineRegs} {nextPc base addr : BitVec 64}
    {newBs : List (BitVec 8)} {totalLen : Nat}
    {post : BitVec 64 → SepProp}
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hrel : ObjLink.relocSiteAt atom.relocs off = some r)
    (hscale : lo12RelocScale? r.kind = some scale := by rfl)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hdec : decodeLo12MemWord? scale (Arm64.word32OfBytesLE atom.bytes off)
      (pl.resolveTarget r.target r.addend) = some inst := by rfl)
    (hsp : checkMemSPAligned inst rb = true)
    (heval : evalMemWrite? (pl.atomAddr atom.id + BitVec.ofNat 64 off) inst rb =
      some (addr, newBs, nextPc, rb'))
    (haddr : addr = base)
    (hlen : newBs.length = totalLen)
    (hcont : Reaches onExit nextPc (ctx ∗ regsOwn rb' ∗ ptsTo base .full newBs ∗ R) post) :
    Reaches onExit (pl.atomAddr atom.id + BitVec.ofNat 64 off)
      (ctx ∗ regsOwn rb ∗ ptsToUninit base totalLen ∗ R) post :=
  with_atom_ldstLo12 hctx hrel hscale halign_atom hdec fun _ hcode halign hdecElf =>
    Reaches.step_evalMemWrite_uninit_exact_in_ctx hcode halign hdecElf hsp heval haddr hlen
      (Reaches.mono_pre (sepConj_mono_left _ (sepConj_elim_right _ ctx)) hcont)

end AtomSep
