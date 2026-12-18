/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs
public import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase -- proof-setup: allow-public-import
import GeneratedLean.CryptoAtoms
import VerifiedLibraries.MuslRust.Proofs.Leaves.Memcpy
import LibsignalBinary.Proofs.Crypto.MlKem.SimdEval
import LibsignalBinary.Proofs.Crypto.MlKem.SimdStep
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdMoves
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdPerm
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdShifts
import LibsignalBinary.Proofs.Crypto.MlKem.Ntt768Step
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common
public import LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh -- proof-setup: allow-public-import

/-!
# `encapsulate1` Phase 5 Base: Byte-Slice Helpers & `16`-Iter `compress_10 + serialize_10` Loop (`Encaps1CompressBase`)

Part of the ML-KEM-768
`encapsulate1` proof (`+0x7744 .. +0x7b74` helpers and `+0x7870 .. +0x7970` inner loop).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase

open Arm64 (leBytes32 leBytes128 word32OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp MachineRegs Dfrac CalleeSavedPreserved
  Reaches regsOwn StackBelow ptsTo ptsToUninit CalleeSavedAt AbiCallOk)
open AtomSep.ObjLink (CodeAtom LinkPlacement CodeAtomLoaded relocSiteAt
  step_atom_call26_frameX30)
open LibsignalBinary.Generated.Crypto (
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom)
open VerifiedLibraries.MuslRust (memcpyUninitSpec memcpyUninitSpec_frameX30 memcpy_uninit_sym_ok)
open CryptoGames.MLKEM (Poly16 Poly compressCoeff compressAndEncode)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16 (PolyVec128 dup8x16
  lane8 lane16 lane32 lane64 ext_lane16 ext_lane32)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.SimdOps (simdAdd8h simdCmltZero8h
  simdSqdmulh4s simdTrn1_8h simdTrn2_8h simdTrn1_4s simdTrn2_4s simdSli4s simdSli2d simdExt16b)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.NttMul (PolyBounded16 PolyRepresents)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Compress (neonCompress8h
  lane16_neonCompress8h neonCompressLane16_spec neonCompressLane16_of_mod)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common (
  byteEncodeChunk_eq_append_half byteEncodeChunkVec_eq_append_half
  compressAndEncode_eq_flatten_chunks)
open LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.EncodeHigh (unpack32
  neonSerialize10Mix neonSerialize10Half neonSerialize10Bytes neonSerialize10Bytes_eq)
open LibsignalBinary.Proofs.Crypto.MlKem.Encaps1Defs (encapsulate1SerializedAtom
  Encaps1Placement Encaps1LoadedCtx ctx_ser ctx_memcpy
  polySlots128 polySlots128_eq_ptsTo poly16VecBytes vecs128Bytes vecs128BytesFrom
  vecSlotsFrom vecSlotsFrom_eq_ptsTo)
open LibsignalBinary.Proofs.Crypto.MlKem.Ntt768SimdBase (subAtom shiftPl
  codeAtomLoaded_subslice_noRelocs dup4x32 simdAdd4s simdShl4s simdUshr4s)

/-! ## 1. Phase-5 Byte-Slice Cache (`+0x7744 .. +0x7b74`), Slot Updaters, & `memcpy` Call Helper -/

theorem let_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C : SepProp} {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : let rb1 := r; Reaches onExit pc (C ∗ regsOwn rb1 ∗ Rest) post) :
    Reaches onExit pc (C ∗ regsOwn r ∗ Rest) post := h

theorem let_regs0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {r : MachineRegs} {Rest : SepProp} {post : BitVec 64 → SepProp}
    (h : let rb1 := r; Reaches onExit pc (regsOwn rb1 ∗ Rest) post) :
    Reaches onExit pc (regsOwn r ∗ Rest) post := h

theorem bupd_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A : SepProp} (B : SepProp) {R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (B ∗ R) post)
    (hpull : P ⊢ A ∗ R := by sep_frame; exact .rfl)
    (hupd : A ⊢ AtomSep.bupd B := by sep_frame) :
    Reaches onExit pc P post :=
  Reaches.bupd_left (hpull.trans ((AtomSep.sepConj_mono_left R hupd).trans (AtomSep.bupd_frame_r B R))) h

theorem rw_slot {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P A : SepProp} (B : SepProp) {R : SepProp} {post : BitVec 64 → SepProp}
    (heq : A ⊢ B) (h : Reaches onExit pc (B ∗ R) post)
    (hpull : P ⊢ A ∗ R := by sep_frame; exact .rfl) :
    Reaches onExit pc P post :=
  Reaches.mono_pre (hpull.trans (AtomSep.sepConj_mono_left R heq)) h

/-- Cached `1,072`-byte instruction slice covering `+0x7744 .. +0x7b74` of `encapsulate1SerializedAtom`. -/
@[expose] def p5RegionBytes : List (BitVec 8) := slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x7744 0x430

private theorem fast_slice_eq {xs sub : List (BitVec 8)} {start len : Nat}
    (hlen : AtomSep.Process.fastLenBytes sub = len)
    (hm : (AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs)).isSome = true) :
    sub = (xs.drop start).take len := by
  cases h : AtomSep.Process.fastMatchBytes sub (AtomSep.Process.fastDropBytes start xs) with
  | none => simp [h] at hm
  | some rem =>
    have hdrop := AtomSep.Process.fastMatchBytes_sound sub h
    rw [AtomSep.Process.fastDropBytes_eq_drop] at hdrop
    rw [AtomSep.Process.fastLenBytes_eq_length] at hlen
    rw [hdrop, ← hlen, List.take_left]

private theorem p5RegionBytes_eq :
    p5RegionBytes = (encapsulate1SerializedAtom.bytes.drop 0x7744).take 0x430 :=
  fast_slice_eq rfl rfl

private theorem serAtom_bytes_len : 0x7b74 ≤ encapsulate1SerializedAtom.bytes.length := by
  rw [← AtomSep.Process.fastLenBytes_eq_length]
  have h : AtomSep.Process.fastLenBytes encapsulate1SerializedAtom.bytes = 31732 := rfl
  omega

private theorem ser_slice_eq {start sub len : Nat} {bs : List (BitVec 8)}
    (hstart : 0x7744 + sub = start) (hbnd : sub + len ≤ 0x430)
    (hbs : bs = (p5RegionBytes.drop sub).take len) :
    bs = (encapsulate1SerializedAtom.bytes.drop start).take len := by
  subst hstart; rw [hbs, p5RegionBytes_eq, List.drop_take, List.drop_drop, List.take_take,
    Nat.min_eq_left (by omega)]

theorem ser_word32_eq {off : Nat} (hbnd : off - 0x7744 + 4 ≤ 0x430) (hge : 0x7744 ≤ off) :
    word32OfBytesLE encapsulate1SerializedAtom.bytes off =
      word32OfBytesLE p5RegionBytes (off - 0x7744) := by
  have htake := ser_slice_eq (start := off) (sub := off - 0x7744) (by omega) hbnd
    (bs := (p5RegionBytes.drop (off - 0x7744)).take 4) rfl
  have hw : ∀ (xs : List (BitVec 8)) (k : Nat),
      word32OfBytesLE xs k = word32OfBytesLE ((xs.drop k).take 4) 0 := by
    intro xs k; simp [word32OfBytesLE, List.getD_eq_getElem?_getD]
  rw [hw encapsulate1SerializedAtom.bytes off, ← htake, ← hw p5RegionBytes (off - 0x7744)]

theorem add_off_bv64 (base : BitVec 64) (a b c : Nat) (h : a + b = c) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  subst h; rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sp_off_bnd {sp : BitVec 64} {off len : Nat}
    (hsp : sp.toNat + 16896 ≤ 2 ^ 64) (hle : off + len ≤ 16896 := by decide)
    (hpos : 0 < len := by decide) :
    (sp + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hoff : (BitVec.ofNat 64 off).toNat = off := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add_of_lt (by rw [hoff]; omega), hoff]; omega

/-- Opaque wrapper around `shiftPl` so symbolic execution never unfolds sub-atom placements
back into the `31,732`-byte `encapsulate1SerializedAtom`. -/
def p5Pl (pl : LinkPlacement) (base : BitVec 64) : LinkPlacement := shiftPl pl base

theorem p5Pl_atomAddr (pl : LinkPlacement) (base : BitVec 64) (id : AtomSep.ObjLink.AtomId) :
    (p5Pl pl base).atomAddr id = base := by rfl

theorem step_seg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {idx start len : Nat} {bs : List (BitVec 8)} {P : SepProp} {post : BitVec 64 → SepProp}
    (hstep : Reaches onExit
      ((p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        (subAtom idx bs).id + BitVec.ofNat 64 0)
      (CodeAtomLoaded (subAtom idx bs)
        (p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ P) post)
    (hctx : P ⊢ Encaps1LoadedCtx pl ∗ P := by sep_frame)
    (hge : 0x7744 ≤ start := by decide) (hbnd_sub : start - 0x7744 + len ≤ 0x430 := by decide)
    (hbs : bs = (p5RegionBytes.drop (start - 0x7744)).take len := by rfl)
    (hlen4 : len % 4 = 0 := by decide) (hstart4 : start % 4 = 0 := by decide)
    (hrel : encapsulate1SerializedAtom.relocs.all
      (fun r => decide (r.offset < start ∨ start + len ≤ r.offset)) = true := by decide) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) P post := by
  have htot : start + len ≤ encapsulate1SerializedAtom.bytes.length := by
    have := serAtom_bytes_len; omega
  have hsub : CodeAtomLoaded encapsulate1SerializedAtom pl ⊢
      CodeAtomLoaded (subAtom idx bs)
        (p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) :=
    codeAtomLoaded_subslice_noRelocs (ser_slice_eq (by omega) hbnd_sub hbs)
      hlen4 hstart4 (by decide) htot hrel
  have hdup : P ⊢ CodeAtomLoaded (subAtom idx bs)
      (p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ P :=
    hctx.trans (AtomSep.sepConj_mono_left P ((ctx_ser pl).trans hsub))
  exact Reaches.mono_pre hdup (by
    change Reaches onExit
      ((pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) + 0#64) _ _ at hstep
    simpa only [BitVec.add_zero] using hstep)

theorem end_seg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {atom : CodeAtom} {start len endOff : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 endOff) P post)
    (hend : start + len = endOff := by decide) :
    Reaches onExit
      ((p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)).atomAddr
        atom.id + BitVec.ofNat 64 len)
      (CodeAtomLoaded atom
        (p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start)) ∗ P)
      post := by
  change Reaches onExit
    ((pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 start) + BitVec.ofNat 64 len) _ _
  rw [add_off_bv64 (pl.atomAddr encapsulate1SerializedAtom.id) start len endOff hend]
  exact h.mono_pre (by sep_frame)

attribute [local irreducible] p5Pl

theorem rw_pc {onExit : ProcessOutcome → Prop} {pc1 pc2 : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hpc : pc1 = pc2) (h : Reaches onExit pc2 P post) : Reaches onExit pc1 P post :=
  hpc ▸ h

theorem step_ser_memcpy_uninit {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (hpl : Encaps1Placement pl) (rb : MachineRegs) {sp dst src : BitVec 64} {cap len off : Nat}
    {dq : Dfrac} {srcBs : List (BitVec 8)} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hven : pl.veneerAt encapsulate1SerializedAtom.id off = none)
    (hsp : sp.toNat % 16 = 0) (hlen : srcBs.length = len)
    (hdst_bnd : dst.toNat + len ≤ 2 ^ 64) (hsrc_bnd : src.toNat + len ≤ 2 ^ 64)
    (hcont : ∀ rb' : MachineRegs, CalleeSavedPreserved rb rb' → rb'.x0 = dst →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 (off + 4))
        (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗
          ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R) post)
    (hrel : relocSiteAt encapsulate1SerializedAtom.relocs off =
      some { offset := off, kind := .call26, target := .sym "memcpy" false, addend := 0 } := by decide)
    (hge : 0x7744 ≤ off := by decide) (hbnd : off - 0x7744 + 4 ≤ 0x430 := by decide)
    (hw : word32OfBytesLE p5RegionBytes (off - 0x7744) &&& 0xfc000000#32 = 0x94000000#32 := by decide)
    (hsp_eq : rb.sp = sp := by rfl)
    (hx0 : rb.x0 = dst := by
      try simp +zetaDelta only [show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl,
        BitVec.add_assoc]
      try rfl)
    (hx1 : rb.x1 = src := by
      try simp +zetaDelta only [show ∀ a b : BitVec 64, Add.add a b = a + b from fun _ _ => rfl,
        BitVec.add_assoc]
      try rfl)
    (hx2 : rb.x2.toNat = len := by rfl)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow sp cap ∗
      ptsToUninit dst len ∗ ptsTo src dq srcBs ∗ R := by sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 off) P post := by
  have hw0 : word32OfBytesLE encapsulate1SerializedAtom.bytes off &&& 0xfc000000#32 =
      0x94000000#32 := by rw [ser_word32_eq hbnd hge]; exact hw
  have hok : AbiCallOk onExit
      (pl.callTarget encapsulate1SerializedAtom.id off (.sym "memcpy" false))
      (Encaps1LoadedCtx pl) (memcpyUninitSpec dq srcBs) := by
    rw [AtomSep.ObjLink.LinkPlacement.callTarget_of_veneerAt_none _ _ _ _ hven]
    exact AbiCallOk.mono_ctx (ctx_memcpy pl) (memcpy_uninit_sym_ok dq srcBs hpl.sym_memcpy)
  have hpre' : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
      (memcpyUninitSpec dq srcBs).pre rb ∗ R := by
    refine hpre.trans ?_; rw [← hsp_eq, ← hx0, ← hx1, ← hx2]; dsimp only [memcpyUninitSpec]
    have hp : srcBs.length = rb.x2.toNat ∧ rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧
        rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64 := by rw [hx0, hx1, hx2]; exact ⟨hlen, hdst_bnd, hsrc_bnd⟩
    sep_frame
  refine Reaches.mono_pre hpre' ?_
  refine step_atom_call26_frameX30 (memcpyUninitSpec_frameX30 dq srcBs) (ctx_ser pl)
    hrel rfl rfl rfl hw0 (by decide) (by rw [hsp_eq]; exact hsp) (Nat.zero_le _) hok ?_
  intro rb' hcs; dsimp only [memcpyUninitSpec]
  rw [add_off_bv64 _ off 4 (off + 4) rfl, hsp_eq, hx0, hx1]
  refine Reaches.mono_pre
    (P' := ⌜rb'.x0 = dst⌝ ∗ (Encaps1LoadedCtx pl ∗ regsOwn rb' ∗ StackBelow sp cap ∗
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ R))
    (by sep_frame) (Reaches.pure_left fun hx0' => hcont rb' hcs hx0')

/-! ## 2. Pure `compress_10 + serialize_10` Algebra & `16`-Iteration Loop (`+0x7870 .. +0x7970`) -/

private def seg7870 : CodeAtom := subAtom 506 (slice_atom_bytes%
  rINvNtNtNtCsfhQiQHXAZCx_14libcrux_ml_kem7ind_cca11incremental4neon23encapsulate1_serializedKj3_Kj440_Kj3c0_Kja_Kj140_Kj2_Kj80_KB1S_KB1W_EB8Atom
  0x7870 0x100)

@[expose] def ser10ChunkAt (u : Poly16) (c : Nat) : List (BitVec 8) :=
  neonSerialize10Bytes
    (neonCompress8h 10 (PolyVec128 u ⟨2 * (c % 16), by omega⟩))
    (neonCompress8h 10 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩))

/-- `320`-byte NEON `compress_10 + serialize_10` output on a `Poly16`. -/
def ser10PolyBytes (u : Poly16) : List (BitVec 8) :=
  ((List.range 16).map (ser10ChunkAt u)).flatten

theorem ser10ChunkAt_length (u : Poly16) (c : Nat) :
    (ser10ChunkAt u c).length = 20 := by simp [ser10ChunkAt, neonSerialize10Bytes_eq]

@[simp] theorem ser10PolyBytes_length (u : Poly16) : (ser10PolyBytes u).length = 320 := by
  dsimp only [ser10PolyBytes, List.range, List.range.loop, List.map, List.flatten]
  simp [ser10ChunkAt_length]

private theorem lane32_and_eq (a b : BitVec 128) (i : Fin 4) :
    lane32 (a &&& b) i = lane32 a i &&& lane32 b i := by ext k hk; simp [lane32]

private theorem shl10_mask32_eq (w : BitVec 32) :
    (w <<< 10) &&& 0x03ffffff#32 = (w <<< 10) &&& (0x0000ffff#32 <<< 10) := by
  ext k hk; simp only [BitVec.getElem_and, BitVec.getElem_shiftLeft]
  by_cases h10 : k < 10
  · simp [h10]
  · simp only [h10]
    rcases (show k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
        k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨
        k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem ser10_compress_eq (vn : BitVec 128) :
    (simdTrn1_8h
      (simdUshr4s (simdSqdmulh4s (simdAdd4s
        (simdShl4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 10 &&&
          5316911905149440998477757220690853887#128)
        (dup4x32 1664#32)) (dup4x32 10321340#32)) 4)
      (simdUshr4s (simdSqdmulh4s (simdAdd4s
        (simdUshr4s (simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn) 6 &&&
          dup4x32 67107840#32)
        (dup4x32 1664#32)) (dup4x32 10321340#32)) 4) &&&
      5311800737928130741176962285842662399#128) = neonCompress8h 10 vn := by
  have hu : simdAdd8h (simdCmltZero8h vn &&& dup8x16 3329#16) vn =
      simdAdd8h vn (simdCmltZero8h vn &&& dup8x16 3329#16) := by
    apply ext_lane16; intro i; simp [BitVec.add_comm]
  have hm32 : (5316911905149440998477757220690853887#128 : BitVec 128) = dup4x32 0x03ffffff#32 := rfl
  have hm16 : (5311800737928130741176962285842662399#128 : BitVec 128) =
      dup8x16 (BitVec.ofNat 16 ((1 <<< 10) - 1)) := rfl
  have hd10 : dup4x32 10321340#32 =
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.pack4x32 (fun _ => 10321340#32) := by
    apply ext_lane32; intro k; simp
  rw [hu, hm32, hm16]; dsimp only [neonCompress8h]
  refine congrArg (· &&& _) (congrArg₂ simdTrn1_8h ?_ ?_)
  · apply ext_lane32; intro k; simp only [Ntt768SimdBase.lane32_simdUshr4s,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32_pack4x32]
    refine congrArg (fun w : BitVec 32 => w >>> (4 : Nat))
      (congrArg (fun x => lane32 x k) (congrArg₂ simdSqdmulh4s ?_ hd10))
    apply ext_lane32; intro j; simp [lane32_and_eq, shl10_mask32_eq]
  · apply ext_lane32; intro k; simp only [Ntt768SimdBase.lane32_simdUshr4s,
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane32_pack4x32]
    refine congrArg (fun w : BitVec 32 => w >>> (4 : Nat))
      (congrArg (fun x => lane32 x k) (congrArg₂ simdSqdmulh4s ?_ hd10))
    apply ext_lane32; intro j
    have hc67 : (67107840#32 : BitVec 32) = 0x0000ffff#32 <<< 10 := rfl
    simp [lane32_and_eq, hc67]

theorem ser10_mix_eq (vn : BitVec 128) :
    let c := neonCompress8h 10 vn
    let mixt := simdSli4s (simdTrn1_8h c c) (simdTrn2_8h c c) 10
    simdSli2d (simdTrn1_4s mixt mixt) (simdTrn2_4s mixt mixt) 20 =
      neonSerialize10Mix (neonCompress8h 10 vn) := by
  dsimp only [neonSerialize10Mix]
  rw [show neonCompress8h 10 vn &&& dup8x16 0x03ff#16 = neonCompress8h 10 vn by
    apply ext_lane16; intro i
    rw [neonCompress8h, show BitVec.ofNat 16 ((1 <<< 10) - 1) = 0x03ff#16 from rfl]
    simp [BitVec.and_assoc]]

private theorem leBytes32_trunc32_eq_unpack32 (m : BitVec 128) :
    leBytes32 (BitVec.truncate 32 m) = unpack32 ((lane64 m 0).truncate 32) := by
  rw [show BitVec.truncate 32 m = (lane64 m 0).truncate 32 by ext k hk; simp [lane64]; omega]; rfl

private theorem trunc8_zext128_eq (b : BitVec 8) :
    BitVec.truncate 8 (BitVec.zeroExtend 128 b) = b := by ext k hk; simp

theorem ptsTo_ser10_merge20 (slotBase : BitVec 64) (c0 c1 : BitVec 128) :
    let m0 := neonSerialize10Mix c0; let m1 := neonSerialize10Mix c1
    (ptsTo slotBase .full (leBytes32 (BitVec.truncate 32 m0)) ∗
     ptsTo (slotBase + 4#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 4))] ∗
     ptsTo (slotBase + 5#64) .full (leBytes32 (BitVec.truncate 32 (simdExt16b m0 m0 8))) ∗
     ptsTo (slotBase + 9#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m0 12))] ∗
     ptsTo (slotBase + 10#64) .full (leBytes32 (BitVec.truncate 32 m1)) ∗
     ptsTo (slotBase + 14#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 4))] ∗
     ptsTo (slotBase + 15#64) .full (leBytes32 (BitVec.truncate 32 (simdExt16b m1 m1 8))) ∗
     ptsTo (slotBase + 19#64) .full [BitVec.truncate 8 (BitVec.zeroExtend 128 (lane8 m1 12))]) =
    ptsTo slotBase .full (neonSerialize10Bytes c0 c1) := by
  intro m0 m1; simp only [leBytes32_trunc32_eq_unpack32, trunc8_zext128_eq]
  dsimp only [neonSerialize10Bytes, neonSerialize10Half]
  change _ = ptsTo slotBase .full
    (((unpack32 ((lane64 m0 0).truncate 32) ++ [lane8 m0 4]) ++
      unpack32 ((lane64 (simdExt16b m0 m0 8) 0).truncate 32) ++ [lane8 m0 12]) ++
     ((unpack32 ((lane64 m1 0).truncate 32) ++ [lane8 m1 4]) ++
      unpack32 ((lane64 (simdExt16b m1 m1 8) 0).truncate 32) ++ [lane8 m1 12]))
  simp only [List.append_assoc]
  rw [AtomSep.ptsTo_append (by simp [unpack32]),
    show BitVec.ofNat 64 (unpack32 ((lane64 m0 0).truncate 32)).length = 4#64 from rfl,
    AtomSep.ptsTo_append (by simp [unpack32]),
    show slotBase + 4#64 + BitVec.ofNat 64 [lane8 m0 4].length = slotBase + 5#64 by rw [BitVec.add_assoc]; rfl,
    AtomSep.ptsTo_append (by simp [unpack32]),
    show slotBase + 5#64 + BitVec.ofNat 64 (unpack32 ((lane64 (simdExt16b m0 m0 8) 0).truncate 32)).length =
      slotBase + 9#64 by rw [BitVec.add_assoc]; rfl,
    AtomSep.ptsTo_append (by simp [unpack32]),
    show slotBase + 9#64 + BitVec.ofNat 64 [lane8 m0 12].length = slotBase + 10#64 by rw [BitVec.add_assoc]; rfl,
    AtomSep.ptsTo_append (by simp [unpack32]),
    show slotBase + 10#64 + BitVec.ofNat 64 (unpack32 ((lane64 m1 0).truncate 32)).length =
      slotBase + 14#64 by rw [BitVec.add_assoc]; rfl,
    AtomSep.ptsTo_append (by simp [unpack32]),
    show slotBase + 14#64 + BitVec.ofNat 64 [lane8 m1 4].length = slotBase + 15#64 by rw [BitVec.add_assoc]; rfl,
    AtomSep.ptsTo_append (by simp [unpack32]),
    show slotBase + 15#64 + BitVec.ofNat 64 (unpack32 ((lane64 (simdExt16b m1 m1 8) 0).truncate 32)).length =
      slotBase + 19#64 by rw [BitVec.add_assoc]; rfl]

theorem ser10PolyBytes_eq_compressAndEncode {Bu : Int} {u : Poly16} {f : Poly}
    (hBu : Bu < 3329) (hbnd : PolyBounded16 Bu u) (hrep : PolyRepresents u f) :
    ser10PolyBytes u = compressAndEncode 10 f := by
  rw [ser10PolyBytes, compressAndEncode_eq_flatten_chunks 10 (by decide) f]
  apply congrArg List.flatten; apply List.map_congr_left; intro c hc
  have hc16 : c < 16 := List.mem_range.mp hc
  rw [ser10ChunkAt, neonSerialize10Bytes_eq,
    byteEncodeChunkVec_eq_append_half, byteEncodeChunk_eq_append_half]
  have hmap_getD : ∀ idx : Nat, (f.map (compressCoeff 10)).getD idx 0 =
      compressCoeff 10 (f.getD idx 0) := fun idx => by
    by_cases hlt : idx < f.size; · simp [Array.getD, hlt]
    · simp only [Array.getD, Array.size_map, hlt, ↓reduceDIte]; decide
  have hlane : ∀ (v : Nat) (hv : v < 32) (j : Fin 8),
      lane16 (neonCompress8h 10 (PolyVec128 u ⟨v, hv⟩)) j =
        BitVec.ofNat 16 ((f.map (compressCoeff 10)).getD (8 * v + j.val) 0) := by
    intro v hv j; have hidx : 8 * v + j.val < 256 := by omega
    rw [lane16_neonCompress8h (by decide) (by decide),
      LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Lane16.lane16_polyVec128, hmap_getD]
    have h_u := hbnd.2 (8 * v + j.val) hidx; have h_r := hrep.2 (8 * v + j.val) hidx
    have hlo : -3329 ≤ (u.getD (8 * v + j.val) 0#16).toInt := by omega
    have hhi : (u.getD (8 * v + j.val) 0#16).toInt < 3329 := by omega
    have hnat := neonCompressLane16_of_mod (d := 10) (by decide) hlo hhi h_r
    have hlt2 := (neonCompressLane16_spec (d := 10) (by decide) hlo hhi).2
    apply BitVec.eq_of_toNat_eq; rw [hnat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]; omega
  apply congrArg₂ List.append
  · apply congrArg (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeHalf 10); funext j
    have h0 : 8 * (2 * (c % 16)) + j.val = 16 * c + j.val := by rw [Nat.mod_eq_of_lt hc16]; omega
    simpa [h0] using hlane (2 * (c % 16)) (by omega) j
  · apply congrArg (LibsignalBinary.Proofs.HookDischarge.CryptoMlKem.Poly.Serialize.Common.byteEncodeHalf 10); funext j
    have h1 : 8 * (2 * (c % 16) + 1) + j.val = 16 * c + (8 + j.val) := by
      rw [Nat.mod_eq_of_lt hc16]; omega
    simpa [h1] using hlane (2 * (c % 16) + 1) (by omega) j

@[expose] def pairSlots32 (u : Poly16) (inPtr : BitVec 64) (c : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 =>
    ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
      (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
       leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗ pairSlots32 u inPtr (c + 1) n

@[expose] def outSlots20 (u : Poly16) (outBase : BitVec 64) (c : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkAt u c) ∗
    outSlots20 u outBase (c + 1) n

@[expose] def uninitSlots20 (outBase : BitVec 64) (c : Nat) : Nat → SepProp
  | 0 => AtomSep.emp
  | n + 1 => ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) 20 ∗ uninitSlots20 outBase (c + 1) n

theorem vecs128_eq_pairSlots32 (u : Poly16) (inPtr : BitVec 64) :
    ptsTo inPtr .full (vecs128BytesFrom (PolyVec128 u) 0 32) = pairSlots32 u inPtr 0 16 := by
  have hstep : ∀ (c n : Nat), c + n ≤ 16 →
      ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
        (vecs128BytesFrom (PolyVec128 u) (2 * c) (2 * n)) = pairSlots32 u inPtr c n := by
    intro c n; induction n generalizing c with
    | zero => intro _; simp [vecs128BytesFrom, pairSlots32]
    | succ m ih =>
      intro hcm; have hc16 : c < 16 := by omega
      rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, vecs128BytesFrom, vecs128BytesFrom,
        ← List.append_assoc, AtomSep.ptsTo_append (by simp [Encaps1Defs.vecs128BytesFrom_length]; omega)]
      have hf0 : (⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * (c % 16), by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt hc16, Nat.mod_eq_of_lt (show 2 * c < 32 by omega)]
      have hf1 : (⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩ : Fin 32) = ⟨2 * (c % 16) + 1, by omega⟩ := by
        ext; simp [Nat.mod_eq_of_lt hc16, Nat.mod_eq_of_lt (show 2 * c + 1 < 32 by omega)]
      rw [show (leBytes128 (PolyVec128 u ⟨(2 * c) % 32, Nat.mod_lt _ (by decide)⟩) ++
          leBytes128 (PolyVec128 u ⟨(2 * c + 1) % 32, Nat.mod_lt _ (by decide)⟩)).length = 32 from rfl,
        add_off_bv64 inPtr (32 * c) 32 (32 * (c + 1)) (by omega), hf0, hf1,
        show 2 * c + 1 + 1 = 2 * (c + 1) by omega, ih (c + 1) (by omega), pairSlots32]
  simpa using hstep 0 16 (by decide)

private theorem polyBytes_eq_pairSlots32 (u : Poly16) (inPtr : BitVec 64) :
    ptsTo inPtr .full (poly16VecBytes u) = pairSlots32 u inPtr 0 16 :=
  vecs128_eq_pairSlots32 u inPtr

theorem outSlots20_eq_ptsTo (u : Poly16) (outBase : BitVec 64) :
    outSlots20 u outBase 0 16 = ptsTo outBase .full (ser10PolyBytes u) := by
  have hstep : ∀ (c n : Nat), c + n ≤ 16 →
      outSlots20 u outBase c n = ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full
        (((List.range n).map fun i => ser10ChunkAt u (c + i)).flatten) := by
    intro c n; induction n generalizing c with
    | zero => intro _; simp [outSlots20]
    | succ m ih =>
      intro hcm
      have hmap : (((List.range (m + 1)).map fun i => ser10ChunkAt u (c + i)).flatten) =
          ser10ChunkAt u c ++ (((List.range m).map fun i => ser10ChunkAt u (c + 1 + i)).flatten) := by
        rw [List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map, Nat.add_zero]
        refine congrArg (ser10ChunkAt u c ++ ·) (congrArg List.flatten ?_)
        apply List.map_congr_left; intro x _; dsimp only [Function.comp]
        exact congrArg (ser10ChunkAt u) (by omega)
      have hlen_tail : (((List.range m).map fun i => ser10ChunkAt u (c + 1 + i)).flatten).length ≤ 320 := by
        have hfl : ∀ xs : List Nat, ((xs.map fun i => ser10ChunkAt u (c + 1 + i)).flatten).length =
            20 * xs.length := fun xs => by
          induction xs with | nil => rfl | cons _ _ iha => simp [ser10ChunkAt_length, iha]; omega
        rw [hfl, List.length_range]; omega
      rw [outSlots20, ih (c + 1) (by omega), hmap,
        AtomSep.ptsTo_append (by rw [ser10ChunkAt_length]; omega), ser10ChunkAt_length,
        add_off_bv64 outBase (20 * c) 20 (20 * (c + 1)) (by omega)]
  simpa [ser10PolyBytes] using hstep 0 16 (by decide)

theorem ptsToUninit_to_uninitSlots20 (outBase : BitVec 64) :
    ptsToUninit outBase 320 ⊢ uninitSlots20 outBase 0 16 := by
  have hstep : ∀ (c n : Nat),
      ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) (20 * n) ⊢ uninitSlots20 outBase c n := by
    intro c n; induction n generalizing c with
    | zero => dsimp only [uninitSlots20, Nat.mul_zero]; sep_frame
    | succ m ih =>
      dsimp only [uninitSlots20]
      have hsplit : ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) (20 * (m + 1)) ⊢
          ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) 20 ∗
          ptsToUninit ((outBase + BitVec.ofNat 64 (20 * c)) + 20#64) (20 * m) := by
        rw [show 20 * (m + 1) = 20 + 20 * m by omega]; sep_frame
      rw [add_off_bv64 outBase (20 * c) 20 (20 * (c + 1)) (by omega)] at hsplit
      exact hsplit.trans (AtomSep.sepConj_mono_right _ (ih (c + 1)))
  simpa using hstep 0 16

set_option maxHeartbeats 400000 in
private theorem step_ser10_iter {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {u : Poly16} {c : Nat} {rb : MachineRegs} {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hc : c < 16)
    (hx8 : rb.x8 = BitVec.ofNat 64 (20 * c) - 320#64)
    (hx9 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) (hx22 : rb.x22 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hnext : c + 1 < 16 → ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x8 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64 →
      rb1.x9 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = outBase ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 →
      rb1.simd.v5 = dup8x16 3329#16 ∧ rb1.simd.v6 = dup4x32 0x03fffc00#32 ∧
        rb1.simd.v7 = dup4x32 1664#32 ∧ rb1.simd.v16 = dup4x32 10321340#32 →
      Reaches onExit (plSub.atomAddr seg7870.id + 0#64)
        (CodeAtomLoaded seg7870 plSub ∗ regsOwn rb1 ∗
          ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
             leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkAt u c) ∗ R) post)
    (hdone : c = 15 → ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = outBase ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (plSub.atomAddr seg7870.id + 0x100#64)
        (CodeAtomLoaded seg7870 plSub ∗ regsOwn rb1 ∗
          ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
            (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
             leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkAt u c) ∗ R) post) :
    Reaches onExit (plSub.atomAddr seg7870.id + 0#64)
      (CodeAtomLoaded seg7870 plSub ∗ regsOwn rb ∗
        ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
           leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
        ptsToUninit (outBase + BitVec.ofNat 64 (20 * c)) 20 ∗ R) post := by
  generalize hv0_eq : PolyVec128 u ⟨2 * (c % 16), by omega⟩ = v0
  generalize hv1_eq : PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩ = v1
  generalize hslIn : inPtr + BitVec.ofNat 64 (32 * c) = slotIn at hx9 ⊢
  generalize hslOut : outBase + BitVec.ofNat 64 (20 * c) = slotBase
  have hslot : Add.add outBase (BitVec.ofNat 64 (20 * c) - 320#64) = slotBase - 320#64 := by
    subst hslOut
    change outBase + (BitVec.ofNat 64 (20 * c) - 320#64) = (outBase + BitVec.ofNat 64 (20 * c)) - 320#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hsplit : CodeAtomLoaded seg7870 plSub ∗ regsOwn rb ∗
      ptsTo slotIn .full (leBytes128 v0 ++ leBytes128 v1) ∗ ptsToUninit slotBase 20 ∗ R ⊢
      CodeAtomLoaded seg7870 plSub ∗ regsOwn rb ∗
        ptsTo slotIn .full (leBytes128 v0 ++ leBytes128 v1) ∗
        ptsToUninit slotBase 4 ∗ ptsToUninit (slotBase + 4#64) 1 ∗
        ptsToUninit (slotBase + 5#64) 4 ∗ ptsToUninit (slotBase + 9#64) 1 ∗
        ptsToUninit (slotBase + 10#64) 4 ∗ ptsToUninit (slotBase + 14#64) 1 ∗
        ptsToUninit (slotBase + 15#64) 4 ∗ ptsToUninit (slotBase + 19#64) 1 ∗ R := by sep_frame
  refine Reaches.mono_pre hsplit ?_
  rcases rb with ⟨_, _, _, _, _, _, _, _, x8, x9, _, _, _, _, _, _, _, _, _, x19, x20, x21, x22,
    x23, x24, x25, x26, _, _, _, _, sp, _, _,
    ⟨_, _, _, _, _, sv5, sv6, sv7, _, _, _, _, _, _, _, _, sv16, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩⟩
  dsimp only at hx8 hx9 hx22 hv5 hv6 hv7 hv16; subst hx8 hx9 hx22 hv5 hv6 hv7 hv16
  ntt768_chunk_steps (latch := false) to 0x08; rw [hslot]
  ntt768_chunk_steps (latch := false) to 0x8c; rw [ser10_compress_eq v0, ser10_compress_eq v1]
  ntt768_chunk_steps (latch := false) to 0xbc; rw [ser10_mix_eq v0, ser10_mix_eq v1]
  ntt768_chunk_steps (latch := false) to 0xfc
  have hm := ptsTo_ser10_merge20 slotBase (neonCompress8h 10 v0) (neonCompress8h 10 v1)
  dsimp only at hm
  rw [show neonSerialize10Bytes (neonCompress8h 10 v0) (neonCompress8h 10 v1) =
    ser10ChunkAt u c by rw [← hv0_eq, ← hv1_eq]; rfl] at hm
  sym_branch hbr
  · apply let_regs; intro rb1
    have hc15 : c < 15 := by
      by_contra hge
      have hc_eq : c = 15 := by omega
      subst hc_eq; nomatch hbr
    have hx8' : rb1.x8 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64 := by
      change (BitVec.ofNat 64 (20 * c) - 320#64) + 20#64 = BitVec.ofNat 64 (20 * (c + 1)) - 320#64
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
          c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hx9' : rb1.x9 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64 := by
      change Add.add (slotIn + 16#64) 32#64 = (inPtr + BitVec.ofNat 64 (32 * (c + 1))) + 16#64
      subst hslIn; change ((inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) + 32#64 = _
      rw [BitVec.add_assoc (inPtr + BitVec.ofNat 64 (32 * c)),
        show (16#64 : BitVec 64) + 32#64 = 32#64 + 16#64 from rfl,
        ← BitVec.add_assoc (inPtr + BitVec.ofNat 64 (32 * c)),
        add_off_bv64 inPtr (32 * c) 32 (32 * (c + 1)) (by omega)]
    refine Reaches.mono_pre ?_
      (hnext (by omega) rb1 rfl hx8' hx9'
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl⟩)
    subst hslIn hslOut hv0_eq hv1_eq; rw [← hm]; sep_frame
  · apply let_regs; intro rb1
    have hc_eq : c = 15 := by
      rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 ∨
          c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 ∨ c = 13 ∨ c = 14 ∨ c = 15 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | nomatch hbr
    refine Reaches.mono_pre ?_ (hdone hc_eq rb1 rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    subst hc_eq hslIn hslOut hv0_eq hv1_eq; rw [← hm]; sep_frame

private theorem step_ser10_loop {onExit : ProcessOutcome → Prop} {plSub : LinkPlacement}
    {u : Poly16} {rb : MachineRegs} {inPtr outBase : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (rem c : Nat) (hsum : c + rem = 16) (hrem : 0 < rem)
    (hx8 : rb.x8 = BitVec.ofNat 64 (20 * c) - 320#64)
    (hx9 : rb.x9 = (inPtr + BitVec.ofNat 64 (32 * c)) + 16#64) (hx22 : rb.x22 = outBase)
    (hv5 : rb.simd.v5 = dup8x16 3329#16) (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32)
    (hv7 : rb.simd.v7 = dup4x32 1664#32) (hv16 : rb.simd.v16 = dup4x32 10321340#32)
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = outBase ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (plSub.atomAddr seg7870.id + 0x100#64)
        (CodeAtomLoaded seg7870 plSub ∗ regsOwn rb1 ∗
          pairSlots32 u inPtr c rem ∗ outSlots20 u outBase c rem ∗ R) post) :
    Reaches onExit (plSub.atomAddr seg7870.id + 0#64)
      (CodeAtomLoaded seg7870 plSub ∗ regsOwn rb ∗
        pairSlots32 u inPtr c rem ∗ uninitSlots20 outBase c rem ∗ R) post := by
  induction rem generalizing c rb R with
  | zero => omega
  | succ m ih =>
    dsimp only [pairSlots32, uninitSlots20]; apply Reaches.mono_pre; swap
    refine step_ser10_iter (u := u)
      (R := pairSlots32 u inPtr (c + 1) m ∗ uninitSlots20 outBase (c + 1) m ∗ R)
      (by omega) hx8 hx9 hx22 hv5 hv6 hv7 hv16 ?_ ?_
    rotate_right 1; · sep_frame
    · intro hm_pos rb1 hsp1 hx8' hx9' hgpr1 hv1; apply Reaches.mono_pre; swap
      refine ih (R := ptsTo (inPtr + BitVec.ofNat 64 (32 * c)) .full
          (leBytes128 (PolyVec128 u ⟨2 * (c % 16), by omega⟩) ++
           leBytes128 (PolyVec128 u ⟨2 * (c % 16) + 1, by omega⟩)) ∗
          ptsTo (outBase + BitVec.ofNat 64 (20 * c)) .full (ser10ChunkAt u c) ∗ R)
        (c + 1) (by omega) (by omega) hx8' hx9' hgpr1.2.2.2.1 hv1.1 hv1.2.1 hv1.2.2.1 hv1.2.2.2 ?_
      swap; · sep_frame
      intro rb2 hsp2 hgpr2
      refine Reaches.mono_pre ?_
        (hcont rb2 (hsp2.trans hsp1)
          ⟨hgpr2.1.trans hgpr1.1, hgpr2.2.1.trans hgpr1.2.1, hgpr2.2.2.1.trans hgpr1.2.2.1,
           hgpr2.2.2.2.1, hgpr2.2.2.2.2.1.trans hgpr1.2.2.2.2.1,
           hgpr2.2.2.2.2.2.1.trans hgpr1.2.2.2.2.2.1,
           hgpr2.2.2.2.2.2.2.1.trans hgpr1.2.2.2.2.2.2.1,
           hgpr2.2.2.2.2.2.2.2.trans hgpr1.2.2.2.2.2.2.2⟩)
      dsimp only [pairSlots32, outSlots20]; sep_frame
    · intro hc15 rb1 hsp1 hgpr1
      have hm0 : m = 0 := by omega
      subst hm0; refine Reaches.mono_pre ?_ (hcont rb1 hsp1 hgpr1)
      dsimp only [pairSlots32, outSlots20]; sep_frame

set_option maxRecDepth 4096 in
theorem step_ser_7870 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {u : Poly16} (rb : MachineRegs) {inPtr outBase : BitVec 64}
    {P R : SepProp} {post : BitVec 64 → SepProp}
    (hcont : ∀ rb1 : MachineRegs, rb1.sp = rb.sp →
      rb1.x19 = rb.x19 ∧ rb1.x20 = rb.x20 ∧ rb1.x21 = rb.x21 ∧ rb1.x22 = outBase ∧
        rb1.x23 = rb.x23 ∧ rb1.x24 = rb.x24 ∧ rb1.x25 = rb.x25 ∧ rb1.x26 = rb.x26 →
      Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7970#64)
        (Encaps1LoadedCtx pl ∗ regsOwn rb1 ∗
          ptsTo inPtr .full (poly16VecBytes u) ∗ ptsTo outBase .full (ser10PolyBytes u) ∗ R) post)
    (hx8 : rb.x8 = 0xfffffffffffffec0#64 := by rfl) (hx9 : rb.x9 = inPtr + 16#64 := by rfl)
    (hx22 : rb.x22 = outBase := by rfl) (hv5 : rb.simd.v5 = dup8x16 3329#16 := by rfl)
    (hv6 : rb.simd.v6 = dup4x32 0x03fffc00#32 := by rfl)
    (hv7 : rb.simd.v7 = dup4x32 1664#32 := by rfl)
    (hv16 : rb.simd.v16 = dup4x32 10321340#32 := by rfl)
    (hpre : P ⊢ Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo inPtr .full (poly16VecBytes u) ∗
      ptsToUninit outBase 320 ∗ R := by sep_frame; exact .rfl) :
    Reaches onExit (pl.atomAddr encapsulate1SerializedAtom.id + 0x7870#64) P post := by
  refine Reaches.mono_pre hpre ?_
  refine step_seg (idx := 506) (start := 0x7870) (len := 0x100) (bs := seg7870.bytes) ?_
  have hpre2 : CodeAtomLoaded seg7870
        (p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 0x7870)) ∗
      (Encaps1LoadedCtx pl ∗ regsOwn rb ∗ ptsTo inPtr .full (poly16VecBytes u) ∗
       ptsToUninit outBase 320 ∗ R) ⊢
      CodeAtomLoaded seg7870
        (p5Pl pl (pl.atomAddr encapsulate1SerializedAtom.id + BitVec.ofNat 64 0x7870)) ∗
      regsOwn rb ∗ pairSlots32 u inPtr 0 16 ∗ uninitSlots20 outBase 0 16 ∗
      (Encaps1LoadedCtx pl ∗ R) := by
    rw [polyBytes_eq_pairSlots32]
    exact (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
      (AtomSep.sepConj_mono_right _ (AtomSep.sepConj_mono_right _
        (AtomSep.sepConj_mono_left _ (ptsToUninit_to_uninitSlots20 outBase)))))).trans (by sep_frame)
  refine (step_ser10_loop 16 0 rfl (by decide) hx8 (by simpa using hx9) hx22 hv5 hv6 hv7 hv16
    ?_).mono_pre hpre2
  intro rb1 hsp1 hgpr1; refine end_seg (endOff := 0x7970) ?_
  rw [← polyBytes_eq_pairSlots32, outSlots20_eq_ptsTo]
  exact (hcont rb1 hsp1 hgpr1).mono_pre (by sep_frame)

/-! ## 4. Stack-Layout Splitting & Polynomial Slot Merging Helpers -/

@[expose] def uninitSizes (sp : BitVec 64) : Nat → List Nat → SepProp
  | _, [] => AtomSep.emp
  | off, [n] => ptsToUninit (sp + BitVec.ofNat 64 off) n
  | off, n :: ns => ptsToUninit (sp + BitVec.ofNat 64 off) n ∗ uninitSizes sp (off + n) ns

theorem ptsToUninit_eq_uninitSizes (sp : BitVec 64) :
    ∀ (off : Nat) (ns : List Nat), off + ns.sum ≤ 16896 →
      ptsToUninit (sp + BitVec.ofNat 64 off) ns.sum = uninitSizes sp off ns
  | _, [], _ => by simp [uninitSizes]
  | off, [n], _ => by simp [uninitSizes]
  | off, n :: m :: rest, hbnd => by
    have hsum : (n :: m :: rest).sum = n + (m :: rest).sum := by simp
    dsimp only [uninitSizes]
    rw [hsum, AtomSep.ptsToUninit_add (by omega), add_off_bv64 sp off n (off + n) rfl,
      ptsToUninit_eq_uninitSizes sp (off + n) (m :: rest) (by omega)]

theorem ptsToUninit_at_eq_uninitSizes (sp : BitVec 64) (off tot : Nat) (ns : List Nat)
    (hsum : ns.sum = tot := by decide) (hbnd : off + tot ≤ 16896 := by decide) :
    ptsToUninit (sp + BitVec.ofNat 64 off) tot = uninitSizes sp off ns := by
  rw [← hsum]; exact ptsToUninit_eq_uninitSizes sp off ns (by omega)

theorem ptsToUninit_sp_eq_uninitSizes (sp : BitVec 64) (ns : List Nat)
    (hsum : ns.sum = 16896 := by decide) :
    ptsToUninit sp 16896 = uninitSizes sp 0 ns := by
  conv_lhs => rw [← hsum, ← BitVec.add_zero sp]
  exact ptsToUninit_eq_uninitSizes sp 0 ns (by omega)

theorem leBytes128_pair_eq_32 {bs : List (BitVec 8)} (hbs : bs.length = 32) :
    leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) = bs := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
    AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero,
    List.take_of_length_le (l := List.drop 16 bs) (by simp [hbs]), List.take_append_drop]

theorem ptsTo_split32_128 (addr : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)}
    (hbs : bs.length = 32) :
    ptsTo addr dq bs = (ptsTo addr dq (leBytes128 (word128OfBytesLE bs 0)) ∗
      ptsTo (addr + 16#64) dq (leBytes128 (word128OfBytesLE bs 16))) := by
  conv_lhs => rw [← leBytes128_pair_eq_32 hbs]
  rw [AtomSep.ptsTo_append (by simp)]; rfl

theorem calleeSavedAt_pair_eq_ptsTo16 (sp v0 v1 : BitVec 64) :
    CalleeSavedAt sp [v0, v1] = ptsTo sp .full (Arm64.leBytes64 v0 ++ Arm64.leBytes64 v1) := by
  rw [AtomSep.CalleeSavedAt_pair, AtomSep.ptsToU64, AtomSep.ptsToU64,
      AtomSep.ptsTo_append (by simp)]; rfl

theorem calleeSavedAt_five_eq (sp v0 v1 v2 v3 v4 : BitVec 64) :
    CalleeSavedAt sp [v0, v1, v2, v3, v4] =
      (AtomSep.ptsToU64 sp .full v0 ∗ AtomSep.ptsToU64 (sp + 0x08#64) .full v1 ∗
       AtomSep.ptsToU64 (sp + 0x10#64) .full v2 ∗ AtomSep.ptsToU64 (sp + 0x18#64) .full v3 ∗
       AtomSep.ptsToU64 (sp + 0x20#64) .full v4) := by
  rw [AtomSep.CalleeSavedAt_cons (by simp), AtomSep.CalleeSavedAt_cons (by simp),
    add_off_bv64 sp 8 8 16 rfl, AtomSep.CalleeSavedAt_cons (by simp),
    add_off_bv64 sp 16 8 24 rfl, AtomSep.CalleeSavedAt_pair, add_off_bv64 sp 24 8 32 rfl]

theorem merge_three_polys (sp : BitVec 64) (off : Nat) (p0 p1 p2 : Poly16) :
    (polySlots128 (sp + BitVec.ofNat 64 off) .full (PolyVec128 p0) ∗
     polySlots128 (sp + BitVec.ofNat 64 (off + 512)) .full (PolyVec128 p1) ∗
     polySlots128 (sp + BitVec.ofNat 64 (off + 1024)) .full (PolyVec128 p2)) =
    ptsTo (sp + BitVec.ofNat 64 off) .full
      (poly16VecBytes p0 ++ poly16VecBytes p1 ++ poly16VecBytes p2) := by
  rw [polySlots128_eq_ptsTo, polySlots128_eq_ptsTo, polySlots128_eq_ptsTo]
  change (ptsTo (sp + BitVec.ofNat 64 off) .full (poly16VecBytes p0) ∗
    ptsTo (sp + BitVec.ofNat 64 (off + 512)) .full (poly16VecBytes p1) ∗
    ptsTo (sp + BitVec.ofNat 64 (off + 1024)) .full (poly16VecBytes p2)) = _
  rw [List.append_assoc, AtomSep.ptsTo_append (by simp), Encaps1Defs.poly16VecBytes_length,
    add_off_bv64 sp off 512 (off + 512) rfl, AtomSep.ptsTo_append (by simp),
    Encaps1Defs.poly16VecBytes_length, add_off_bv64 sp (off + 512) 512 (off + 1024) (by omega)]

theorem merge_three_polys_rest (sp : BitVec 64) (off : Nat) (p0 p1 p2 : Poly16)
    (Rest : SepProp) :
    (polySlots128 (sp + BitVec.ofNat 64 off) .full (PolyVec128 p0) ∗
     polySlots128 (sp + BitVec.ofNat 64 (off + 512)) .full (PolyVec128 p1) ∗
     polySlots128 (sp + BitVec.ofNat 64 (off + 1024)) .full (PolyVec128 p2) ∗ Rest) =
    (ptsTo (sp + BitVec.ofNat 64 off) .full
      (poly16VecBytes p0 ++ poly16VecBytes p1 ++ poly16VecBytes p2) ∗ Rest) := by
  rw [← AtomSep.sepConj_assoc (polySlots128 (sp + BitVec.ofNat 64 (off + 512)) .full (PolyVec128 p1)),
      ← AtomSep.sepConj_assoc (polySlots128 (sp + BitVec.ofNat 64 off) .full (PolyVec128 p0)),
      merge_three_polys sp off p0 p1 p2]

theorem merge_e2_eb0 (sp : BitVec 64) (e2 : Poly16) :
    vecSlotsFrom sp .full (PolyVec128 e2) 0xeb0 0 32 =
      ptsTo (sp + 0xeb0#64) .full (poly16VecBytes e2) := by
  simpa [poly16VecBytes, vecs128Bytes] using
    vecSlotsFrom_eq_ptsTo sp .full (PolyVec128 e2) 0xeb0 0 32 (by decide)

end LibsignalBinary.Proofs.Crypto.MlKem.Encaps1CompressBase
