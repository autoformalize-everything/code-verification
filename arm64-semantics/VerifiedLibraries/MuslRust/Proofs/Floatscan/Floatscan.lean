/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.FloatscanHexParse
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 600000

/-!
# Musl `__floatscan` Complete Placement-Generic Machine Proof

Verifies the complete `__floatscan(f, prec, pok)` atom (`floatscanAtom`, 739 insns, 176B frame):
- `prec > 2` early return (`+09ac`)
- Leading ASCII whitespace skip loop (`+0068..+008c`) & optional `+`/`-` sign (`+0090..+010c`)
- `inf`/`infinity` case-insensitive parser with `pok`-dependent unget ladder (`+0110..+0230`, `+0a0c..+0a78`, `+0b24..+0b88`)
- `nan`/`nan(n-char-seq)` parser with `pok`-dependent unget loop (`+0a7c..+0b20`, `+0378..+03ec`, `+09f8..+0a08`)
- `0x`/`0X` hexfloat dispatch (`+02d4..+0300` -> `floatscan_hex_404_ok` in `FloatscanHexParse.lean`)
- Decimal fallback tail-call (`+0304..+033c` -> parametric `decfloatSpec` at `decfloatAddr pl`).

Exports `decfloatSpec`, `floatscanSpec`, `FloatscanCallees`, `FloatscanIface`, and `mkFloatscanIface`.
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Specifications, Context, Placement, & Interface Bundle -/

public section

/-- Placement-generic `AbiSpec` for musl's `decfloat(f, c, bits, emin, sign, pok)` (`decfloatAtom`),
    entered with `f->rpos = rpos + (cIdx + 1)` after the caller has read byte `c0` at index `cIdx`
    inside a NUL-terminated buffer `bs` at `rpos`. -/
@[expose] def decfloatSpec (ops : F128Ops)
    (f rpos shend shlim tp : BitVec 64)
    (c0 : BitVec 8) (bits emin sign pok : BitVec 32)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (oldErrno : BitVec 32) (decStk : Nat) (PSh QSh : SepProp) : AbiSpec :=
  let res := decfloatPure ops (bs.drop (cIdx + 1)) c0 bits emin sign pok
  { stackNeed := decStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = BitVec.zeroExtend 32 c0 ∧
        BitVec.truncate 32 rb.x2 = bits ∧ BitVec.truncate 32 rb.x3 = emin ∧
        BitVec.truncate 32 rb.x4 = sign ∧ BitVec.truncate 32 rb.x5 = pok ∧
        shlim.msb = false ∧
        24 ≤ bits.toInt ∧ bits.toInt ≤ 113 ∧
        -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0 ∧
        (c0 ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + 1)) ∧
        cIdx + 1 ≤ bs.length ∧
        rpos.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length < 2 ^ 62 ∧
        (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 1))) ∗
      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
      ptsTo rpos dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh,
    post := fun _ rb' =>
      ⌜rb'.simd.v0 = res.retVal⌝ ∗
      ptsTo rpos dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
      (if res.didResetShlim then QSh
       else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + res.consumed))) ∗
         ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
         ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) }

/-- Upper bound on stack needed by `__floatscan`. -/
@[expose] def floatscanStk (addStk subStk mulStk shStk decStk : Nat) : Nat :=
  max (0xb0 + hexCalleeStk addStk subStk mulStk shStk) (max (0xb0 + shStk) (max decStk (0x20b0 + shStk)))

/-- Placement-generic `AbiSpec` for musl's `__floatscan(f, prec, pok)` over a NUL-terminated buffer `bs`. -/
@[expose] def floatscanSpec (ops : F128Ops)
    (f rpos shend shlim tp : BitVec 64)
    (prec pok : BitVec 32)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (addStk subStk mulStk shStk decStk : Nat)
    (PSh QSh : SepProp) : AbiSpec :=
  let res := floatscanPure ops bs prec pok
  { stackNeed := floatscanStk addStk subStk mulStk shStk decStk,
    pre := fun rb =>
      ⌜rb.x0 = f ∧ BitVec.truncate 32 rb.x1 = prec ∧ BitVec.truncate 32 rb.x2 = pok ∧
        shlim.msb = false ∧
        0#8 ∈ bs ∧
        rpos.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length < 2 ^ 62 ∧
        (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos) ∗
      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
      ptsTo rpos dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh,
    post := fun _ rb' =>
      ⌜rb'.simd.v0 = res.retVal⌝ ∗
      ptsTo rpos dqBuf bs ∗
      tpidrOwn .discarded tp ∗
      ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
      (if res.didResetShlim then QSh
       else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
         ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
         ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) }

/-- Persistent code + rodata context for `__floatscan`. -/
@[expose] def floatscanCodeCtx (pl : LinkPlacement) : SepProp :=
  floatscanHexParseCodeCtx pl ∗
  CodeAtomLoaded floatscanAtom pl ∗
  RODataAtomLoaded cSWTCH_38Atom pl ∗
  RODataAtomLoaded cSWTCH_39Atom pl ∗
  RODataAtomLoaded cst16_off60Atom pl ∗
  RODataAtomLoaded cst16_off70Atom pl ∗
  RODataAtomLoaded cst16_off80Atom pl

instance instSepPersistentFloatscanCodeCtx (pl : LinkPlacement) :
    SepPersistent (floatscanCodeCtx pl) := by
  unfold floatscanCodeCtx; infer_instance

/-- Placement obligations for `__floatscan`. -/
@[expose] def FloatscanPlacement (pl : LinkPlacement) : Prop :=
  FloatscanHexParsePlacement pl ∧
  pl.symAddr "__floatscan" = pl.atomAddr floatscanAtom.id ∧
  pl.veneerAt floatscanAtom.id 0x33c = none ∧
  pl.veneerAt floatscanAtom.id 0xb48 = none ∧
  pl.veneerAt floatscanAtom.id 0xb68 = none

/-- Bundled callees for `__floatscan` (hexfloat callees + `decfloat`). -/
structure FloatscanCallees (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ops : F128Ops) (addStk subStk mulStk decStk : Nat) where
  hex : FloatscanHexCallees onExit pl ops addStk subStk mulStk
  ctxDec : SepProp
  [isPersDec : SepPersistent ctxDec]
  hDecfloat : ∀ {shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
      f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim bs cIdx oldErrno PSh QSh,
    (∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) →
    AbiCallOk onExit (decfloatAddr pl) (ctxDec ∗ ctxSh)
      (decfloatSpec ops f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim bs cIdx
        oldErrno (max decStk (0x20b0 + shStk)) PSh QSh)

attribute [instance] FloatscanCallees.isPersDec

end

/-! ## 2. Private Rodata Materialization & Standalone BitVec Helpers -/

private theorem cSWTCH_38_ro_fs :
    cSWTCH_38Atom.relocs = [] ∧
    cSWTCH_38Atom.bytes = leBytes32 24#32 ++ leBytes32 53#32 ++ leBytes32 113#32 := by
  decide +kernel

private theorem cSWTCH_39_ro_fs :
    cSWTCH_39Atom.relocs = [] ∧
    cSWTCH_39Atom.bytes =
      leBytes32 (BitVec.ofInt 32 (-149)) ++
      leBytes32 (BitVec.ofInt 32 (-1074)) ++
      leBytes32 (BitVec.ofInt 32 (-16494)) := by
  decide +kernel

private theorem cst16_off60_ro_fs :
    cst16_off60Atom.relocs = [] ∧ cst16_off60Atom.bytes = leBytes128 f128PosInf := by
  decide +kernel

private theorem cst16_off70_ro_fs :
    cst16_off70Atom.relocs = [] ∧ cst16_off70Atom.bytes = leBytes128 f128NegInf := by
  decide +kernel

private theorem cst16_off80_ro_fs :
    cst16_off80Atom.relocs = [] ∧ cst16_off80Atom.bytes = leBytes128 f128QNaN := by
  decide +kernel

private def fsRodataPts (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded floatscanAtom pl ∗
  ptsTo (pl.atomAddr cSWTCH_38Atom.id) .discarded (leBytes32 24#32 ++ leBytes32 53#32 ++ leBytes32 113#32) ∗
  ptsTo (pl.atomAddr cSWTCH_39Atom.id) .discarded
    (leBytes32 (BitVec.ofInt 32 (-149)) ++ leBytes32 (BitVec.ofInt 32 (-1074)) ++
      leBytes32 (BitVec.ofInt 32 (-16494))) ∗
  ptsTo (pl.atomAddr cst16_off60Atom.id) .discarded (leBytes128 f128PosInf) ∗
  ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (leBytes128 f128NegInf) ∗
  ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN)

private instance instSepPersistentFsRodataPts (pl : LinkPlacement) :
    SepPersistent (fsRodataPts pl) := by
  unfold fsRodataPts; infer_instance

private theorem fsCodeCtx_entails_pts (pl : LinkPlacement) :
    floatscanCodeCtx pl ⊢ floatscanHexParseCodeCtx pl ∗ fsRodataPts pl := by
  unfold floatscanCodeCtx fsRodataPts
  have h38 : RODataAtomLoaded cSWTCH_38Atom pl ⊢
      ptsTo (pl.atomAddr cSWTCH_38Atom.id) .discarded (leBytes32 24#32 ++ leBytes32 53#32 ++ leBytes32 113#32) := by
    rw [← cSWTCH_38_ro_fs.2]; exact roDataAtomLoaded_noRelocs cSWTCH_38_ro_fs.1 rfl
  have h39 : RODataAtomLoaded cSWTCH_39Atom pl ⊢
      ptsTo (pl.atomAddr cSWTCH_39Atom.id) .discarded
        (leBytes32 (BitVec.ofInt 32 (-149)) ++ leBytes32 (BitVec.ofInt 32 (-1074)) ++
          leBytes32 (BitVec.ofInt 32 (-16494))) := by
    rw [← cSWTCH_39_ro_fs.2]; exact roDataAtomLoaded_noRelocs cSWTCH_39_ro_fs.1 rfl
  have h60 : RODataAtomLoaded cst16_off60Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off60Atom.id) .discarded (leBytes128 f128PosInf) := by
    rw [← cst16_off60_ro_fs.2]; exact roDataAtomLoaded_noRelocs cst16_off60_ro_fs.1 rfl
  have h70 : RODataAtomLoaded cst16_off70Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (leBytes128 f128NegInf) := by
    rw [← cst16_off70_ro_fs.2]; exact roDataAtomLoaded_noRelocs cst16_off70_ro_fs.1 rfl
  have h80 : RODataAtomLoaded cst16_off80Atom pl ⊢
      ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN) := by
    rw [← cst16_off80_ro_fs.2]; exact roDataAtomLoaded_noRelocs cst16_off80_ro_fs.1 rfl
  exact sepConj_mono (Entails.refl _)
    (sepConj_mono (Entails.refl _) (sepConj_mono h38 (sepConj_mono h39 (sepConj_mono h60 (sepConj_mono h70 h80)))))

private theorem byte_forall_fs (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ i : Fin 256, P (BitVec.ofNat 8 i.val)) (c : BitVec 8) : P c := by
  have h1 := h ⟨c.toNat, c.isLt⟩
  simpa [BitVec.ofNat_toNat] using h1

private theorem sp_sub_0xb0_align16_fs {sp : BitVec 64} (hsp0 : sp.toNat % 16 = 0) :
    (sp - 0xb0#64).toNat % 16 = 0 := by bv_omega

private theorem truncate32_zext64_fs (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by bv_omega

private theorem trunc32_zext64_byte_fs (b : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 b) = BitVec.zeroExtend 32 b := by
  revert b; apply byte_forall_fs; decide +kernel

private theorem byte_zext32_eq_iff_fs (a b : BitVec 8) :
    BitVec.zeroExtend 32 a = BitVec.zeroExtend 32 b ↔ a = b := by
  constructor
  · intro h; apply BitVec.eq_of_toNat_eq
    have h1 := congrArg BitVec.toNat h
    simp only [BitVec.zeroExtend, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by have := a.isLt; omega : a.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by have := b.isLt; omega : b.toNat < 2 ^ 32)] at h1
    exact h1
  · intro h; rw [h]

private theorem trunc32_or_imm20_fs (c : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 c) ||| 0x2000000020#64) =
    BitVec.zeroExtend 32 (c ||| 0x20#8) := by
  revert c; apply byte_forall_fs; decide +kernel

private theorem trunc32_zext64_or_imm20_fs (c : BitVec 8) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 c ||| 0x2000000020#64) =
    BitVec.zeroExtend 32 (c ||| 0x20#8) := by
  revert c; apply byte_forall_fs; decide +kernel

private theorem isSpace_ccmp_cond_fs (c : BitVec 8) :
    ConditionHolds .LS
      (if (BitVec.zeroExtend 32 c != 0x20#32) = true then
        subPState (BitVec.zeroExtend 32 c - 0x09#32) 0x04#32
      else PState.ofBits4 0#4) = isAsciiSpaceByte c := by
  revert c; apply byte_forall_fs; decide +kernel

private theorem sign_tst_eq_fs (c : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 c - 0x2b#32) &&& 0xfffffffdfffffffd#64) == 0#32) =
    (c == 0x2b#8 || c == 0x2d#8) := by
  revert c; apply byte_forall_fs; decide +kernel

private theorem nan_seq_ccmp_cond_fs (c : BitVec 8) :
    let w1 := BitVec.truncate 32 (BitVec.zeroExtend 64 c &&& 0xffffffdfffffffdf#64) - 0x41#32
    let w2 := BitVec.zeroExtend 32 c - 0x30#32
    (ConditionHolds .LS
      (if decide (0x19#32 < w1) = true then
        subPState w2 0x09#32
      else PState.ofBits4 0#4) || (c == 0x5f#8)) = isNanSeqByte c := by
  revert c; apply byte_forall_fs; decide +kernel

private theorem nan_seq_first_ls_fs (c : BitVec 8) :
    let w1 := BitVec.truncate 32 (BitVec.zeroExtend 64 c &&& 0xffffffdfffffffdf#64) - 0x41#32
    let w2 := BitVec.zeroExtend 32 c - 0x30#32
    ConditionHolds .LS
      (if decide (0x19#32 < w1) = true then
        subPState w2 0x09#32
      else PState.ofBits4 0#4) = true →
    isNanSeqByte c = true := by
  revert c; apply byte_forall_fs; decide +kernel

private theorem rpos_sub_k_fs (rpos : BitVec 64) (n k : Nat) (hk : k ≤ n) :
    rpos + BitVec.ofNat 64 n - BitVec.ofNat 64 k = rpos + BitVec.ofNat 64 (n - k) := by
  have : (n - k) + k = n := by omega
  bv_omega

private theorem mem_zero_drop_lt_fs (bs : List (BitVec 8)) (k : Nat) (h : 0#8 ∈ bs.drop k) :
    k < bs.length := by
  by_cases hlt : k < bs.length
  · exact hlt
  · rw [List.drop_of_length_le (by omega)] at h; cases h

private theorem mem_zero_drop_succ_fs {bs : List (BitVec 8)} {k : Nat} (hlt : k < bs.length)
    (h : 0#8 ∈ bs.drop k) (hne : bs[k]'hlt ≠ 0#8) : 0#8 ∈ bs.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hlt] at h
  rcases List.mem_cons.mp h with heq | hmem
  · exact absurd heq.symm hne
  · exact hmem

private theorem ptsTo_focus_byte_fs (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (idx : Nat) (hlt : idx < bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      sepExists fun R => R ∗ ⌜ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R ⊢ ptsTo base dq bs⌝ := by
  have hOrig : bs = bs.take idx ++ ([bs[idx]'hlt] ++ bs.drop (idx + 1)) := by
    have h1 := (List.take_append_drop idx bs).symm
    rw [List.drop_eq_getElem_cons hlt] at h1; exact h1
  have hLenTake : (bs.take idx).length = idx := by rw [List.length_take]; omega
  have h1 : ptsTo base dq bs =
      ptsTo base dq (bs.take idx) ∗
      ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗
      ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1)) := by
    rw [show ptsTo base dq bs = ptsTo base dq (bs.take idx ++ ([bs[idx]'hlt] ++ bs.drop (idx + 1))) from
      congrArg (ptsTo base dq) hOrig]
    rw [ptsTo_append (by simp only [List.length_append, List.length_singleton, hLenTake, List.length_drop]; omega),
      hLenTake,
      ptsTo_append (by simp only [List.length_singleton, List.length_drop]; bv_omega)]
    rw [List.length_singleton, show base + BitVec.ofNat 64 idx + BitVec.ofNat 64 1 =
        base + BitVec.ofNat 64 (idx + 1) by bv_omega]
  rw [h1]
  let R := ptsTo base dq (bs.take idx) ∗ ptsTo (base + BitVec.ofNat 64 (idx + 1)) dq (bs.drop (idx + 1))
  refine Entails.trans (by dsimp only [R]; sep_perm : _ ⊢ ptsTo (base + BitVec.ofNat 64 idx) dq [bs[idx]'hlt] ∗ R)
    (sepConj_mono (Entails.refl _) (Entails.trans ?_ (sepExists_intro _ R)))
  refine Entails.trans (by sep_perm : _ ⊢ R ∗ emp)
    (sepConj_mono (Entails.refl _) (pure_intro (by dsimp only [R]; sep_perm)))

private theorem word64_pair_lo_fs (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [leBytes64_length])
  rw [htake]; exact word64OfBytesLE_append_leBytes64_zero a (leBytes64 b)

private theorem word64_pair_hi_fs (a b : BitVec 64) :
    word64OfBytesLE (readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have htake : readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp only [readSlice, List.drop_zero]
    exact List.take_of_length_le (by simp [leBytes64_length])
  rw [htake, word64OfBytesLE_append_leBytes64_eight a (leBytes64 b), word64OfBytesLE_leBytes64]

private theorem floatscanEmin_bounds_fs (n : Nat) (hn : n ≤ 2) :
    -17000 ≤ (floatscanEmin n).toInt ∧ (floatscanEmin n).toInt ≤ 0 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> decide

private theorem word32_ro_focus_fs (base : BitVec 64) (w0 w1 w2 : BitVec 32)
    (prec : BitVec 32) (hprec : prec.toNat ≤ 2) :
    ptsTo base .discarded (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2) ⊢
      ptsTo (base + (BitVec.zeroExtend 64 prec <<< 2)) .discarded
        (leBytes32 (if prec.toNat = 0 then w0 else if prec.toNat = 1 then w1 else w2)) := by
  have hLen : ∀ w : BitVec 32, (leBytes32 w).length = 4 := fun _ => by simp [leBytes32]
  have hp : prec = 0#32 ∨ prec = 1#32 ∨ prec = 2#32 := by
    rcases (by omega : prec.toNat = 0 ∨ prec.toNat = 1 ∨ prec.toNat = 2) with h | h | h
    · left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; left; exact BitVec.eq_of_toNat_eq (by simpa using h)
    · right; right; exact BitVec.eq_of_toNat_eq (by simpa using h)
  have hSplit1 : ptsTo base .discarded (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2) =
      ptsTo base .discarded (leBytes32 w0) ∗
      ptsTo (base + 4#64) .discarded (leBytes32 w1 ++ leBytes32 w2) := by
    rw [List.append_assoc]
    have h := ptsTo_split_prefix (addr := base) (dq := .discarded)
      (bs := leBytes32 w0 ++ (leBytes32 w1 ++ leBytes32 w2)) (n := 4)
      (by simp [hLen]) (by simp [hLen])
    rw [List.take_left' (hLen w0), List.drop_left' (hLen w0)] at h
    exact h
  have hSplit2 : ptsTo (base + 4#64) .discarded (leBytes32 w1 ++ leBytes32 w2) =
      ptsTo (base + 4#64) .discarded (leBytes32 w1) ∗
      ptsTo (base + 8#64) .discarded (leBytes32 w2) := by
    have h := ptsTo_split_prefix (addr := base + 4#64) (dq := .discarded)
      (bs := leBytes32 w1 ++ leBytes32 w2) (n := 4)
      (by simp [hLen]) (by simp [hLen])
    rw [List.take_left' (hLen w1), List.drop_left' (hLen w1),
      show base + 4#64 + BitVec.ofNat 64 4 = base + 8#64 by bv_omega] at h
    exact h
  rw [hSplit1, hSplit2]
  rcases hp with rfl | rfl | rfl
  · simp only [BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte,
      show BitVec.zeroExtend 64 0#32 <<< 2 = 0#64 from rfl, BitVec.add_zero]
    sep_cancel
  · simp only [BitVec.toNat_ofNat, show (1 : Nat) % 2 ^ 32 = 1 from rfl,
      show (1 : Nat) ≠ 0 by omega, ↓reduceIte,
      show BitVec.zeroExtend 64 1#32 <<< 2 = 4#64 from rfl]
    sep_cancel
  · simp only [BitVec.toNat_ofNat, show (2 : Nat) % 2 ^ 32 = 2 from rfl,
      show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte,
      show BitVec.zeroExtend 64 2#32 <<< 2 = 8#64 from rfl]
    sep_cancel

/-! ## 3. Complete `__floatscan` Machine Proof -/

private theorem floatscanBits_ite_fs (n : Nat) (hn : n ≤ 2) :
    (if n = 0 then 24#32 else if n = 1 then 53#32 else 113#32) = floatscanBits n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> rfl

private theorem floatscanEmin_ite_fs (n : Nat) (hn : n ≤ 2) :
    (if n = 0 then BitVec.ofInt 32 (-149)
     else if n = 1 then BitVec.ofInt 32 (-1074)
     else BitVec.ofInt 32 (-16494)) = floatscanEmin n := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;> rfl

/-- Complete placement-generic proof of `__floatscan` (`floatscanAtom`), matching `floatscanPure`. -/
@[fn_spec "__floatscan"]
public theorem floatscan_sym_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk shStk decStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : FloatscanPlacement pl)
    (C : FloatscanCallees onExit pl ops addStk subStk mulStk decStk)
    (f rpos shend shlim tp : BitVec 64)
    (prec pok : BitVec 32)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (oldErrno : BitVec 32) (PSh QSh : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) :
    AbiCallOk onExit (pl.symAddr "__floatscan")
      (floatscanCodeCtx pl ∗ C.hex.ctx ∗ C.ctxDec ∗ ctxSh)
      (floatscanSpec ops f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs
        oldErrno addStk subStk mulStk shStk decStk PSh QSh) := by
  have ⟨hPlHP, hSym, hv33c, hvb48, hvb68⟩ := hPl
  intro rb0 cap hsp0 hCap
  let P : SepProp := emp
  rw [hSym]
  dsimp only [floatscanSpec, floatscanStk] at hCap ⊢
  sym_open_inv as ⟨hx0, hx1, hx2, hshlim, hZero0, hbd, hLen, hNoShend⟩
  sep_apply (fsCodeCtx_entails_pts pl)
  have hrb0 : rb0 = { rb0 with x0 := f } := by
    cases rb0; simp only [MachineRegs.mk.injEq, and_true]; exact hx0
  sep_apply (Entails.of_eq (congrArg regsOwn hrb0))
  unfold fsRodataPts
  sym_steps 1
  sym_branch hPrecHi
  · -- `prec > 2` (`+09ac`): return `0#128` immediately
    have hGt2 : 2 < prec.toNat := by
      rw [hx1] at hPrecHi
      have h1 : BitVec.truncate 32 2#64 < prec := by simpa [BitVec.truncate] using hPrecHi
      exact BitVec.lt_def.mp h1
    simp only [floatscanPure, hGt2, ↓reduceIte, Option.getD, Bool.false_eq_true, BitVec.add_zero]
    sym_steps 2
    sym_pack_post
  · -- `prec ≤ 2` (`+0008..+0044`): allocate `0xb0` frame, load `bits` and `emin`
    have hLe2 : prec.toNat ≤ 2 := by
      rw [hx1] at hPrecHi
      have h1 : prec ≤ BitVec.truncate 32 2#64 := by simpa [BitVec.truncate] using hPrecHi
      exact BitVec.le_def.mp h1
    have hNotGt2 : ¬ (2 < prec.toNat) := by omega
    have hCapHex : hexCalleeStk addStk subStk mulStk shStk ≤ cap - 0xb0 := by omega
    have hCapSh : shStk ≤ cap - 0xb0 := by omega
    have hCapDec : max decStk (0x20b0 + shStk) ≤ cap := by omega
    let bits := floatscanBits prec.toNat
    let emin := floatscanEmin prec.toNat
    have hBitsEq : (if prec.toNat = 0 then 24#32 else if prec.toNat = 1 then 53#32 else 113#32) = bits :=
      floatscanBits_ite_fs prec.toNat hLe2
    have hEminEq : (if prec.toNat = 0 then BitVec.ofInt 32 (-149)
        else if prec.toNat = 1 then BitVec.ofInt 32 (-1074)
        else BitVec.ofInt 32 (-16494)) = emin :=
      floatscanEmin_ite_fs prec.toNat hLe2
    have hEminBd : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0 := floatscanEmin_bounds_fs prec.toNat hLe2
    have hBitsBd : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113 := by
      dsimp only [bits, floatscanBits]
      rcases Nat.le_succ_iff.mp hLe2 with h1 | h2
      · rcases Nat.le_succ_iff.mp h1 with h0 | h1'
        · rw [Nat.le_zero.mp h0]; decide
        · rw [h1']; decide
      · rw [h2]; decide
    -- Focus the exact `cSWTCH_38[prec]` and `cSWTCH_39[prec]` entries before stepping
    sep_apply (word32_ro_focus_fs (pl.atomAddr cSWTCH_38Atom.id) 24#32 53#32 113#32 prec hLe2)
    sep_apply (word32_ro_focus_fs (pl.atomAddr cSWTCH_39Atom.id)
      (BitVec.ofInt 32 (-149)) (BitVec.ofInt 32 (-1074)) (BitVec.ofInt 32 (-16494)) prec hLe2)
    rw [hBitsEq, hEminEq]
    sym_stack_alloc 0xb0
    have hsp_le : 0xb0 ≤ rb0.sp.toNat := by omega
    have hsp16 : (rb0.sp - 0xb0#64).toNat % 16 = 0 := sp_sub_0xb0_align16_fs hsp0
    stack_frame split (rb0.sp - 0xb0#64) [16, 16, 16, 32, 16, 80]
    rw [show rb0.sp - 0xb0#64 + 16#64 = rb0.sp - 0xa0#64 by bv_omega,
      show rb0.sp - 0xb0#64 + 32#64 = rb0.sp - 0x90#64 by bv_omega,
      show rb0.sp - 0xb0#64 + 48#64 = rb0.sp - 0x80#64 by bv_omega,
      show rb0.sp - 0xb0#64 + 80#64 = rb0.sp - 0x60#64 by bv_omega,
      show rb0.sp - 0xb0#64 + 96#64 = rb0.sp - 0x50#64 by bv_omega]
    -- Step `+0008..+0044`: save callee-saved regs, load `bits` (`w21`), `emin` (`w22`), `shend` (`x2`), jump to `+0068`
    sym_steps 11
    rw [hx1,
      show BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 prec)) =
        BitVec.zeroExtend 64 prec by simp [BitVec.truncate, BitVec.zeroExtend],
      show Add.add (Arm64.Obj.pageOf (pl.atomAddr cSWTCH_38AtomId)) (Arm64.Obj.lo12Of (pl.atomAddr cSWTCH_38AtomId)) =
        pl.atomAddr cSWTCH_38AtomId from AtomSep.Pure.pageOf_add_lo12Of _]
    sym_steps 5
    -- =========================================================================
    -- Shared Exit Helpers (all reusable across `inf`, `nan`, `0x`, and decimal)
    -- =========================================================================
    have hJoin176 :
        ptsToUninit (rb0.sp - 0xb0#64) 16 ∗ ptsToUninit (rb0.sp - 0xa0#64) 16 ∗
        ptsToUninit (rb0.sp - 0x90#64) 16 ∗ ptsToUninit (rb0.sp - 0x80#64) 32 ∗
        ptsToUninit (rb0.sp - 0x60#64) 16 ∗ ptsToUninit (rb0.sp - 0x50#64) 80 =
        ptsToUninit (rb0.sp - 0xb0#64) 0xb0 := by
      have s1 := ptsToUninit_split (rb0.sp - 0xb0#64) 16 160 (by bv_omega)
      have s2 := ptsToUninit_split (rb0.sp - 0xa0#64) 16 144 (by bv_omega)
      have s3 := ptsToUninit_split (rb0.sp - 0x90#64) 16 128 (by bv_omega)
      have s4 := ptsToUninit_split (rb0.sp - 0x80#64) 32 96 (by bv_omega)
      have s5 := ptsToUninit_split (rb0.sp - 0x60#64) 16 80 (by bv_omega)
      rw [show rb0.sp - 0xb0#64 + BitVec.ofNat 64 16 = rb0.sp - 0xa0#64 by bv_omega] at s1
      rw [show rb0.sp - 0xa0#64 + BitVec.ofNat 64 16 = rb0.sp - 0x90#64 by bv_omega] at s2
      rw [show rb0.sp - 0x90#64 + BitVec.ofNat 64 16 = rb0.sp - 0x80#64 by bv_omega] at s3
      rw [show rb0.sp - 0x80#64 + BitVec.ofNat 64 32 = rb0.sp - 0x60#64 by bv_omega] at s4
      rw [show rb0.sp - 0x60#64 + BitVec.ofNat 64 16 = rb0.sp - 0x50#64 by bv_omega] at s5
      rw [s1, s2, s3, s4, s5]
    -- Shared epilogue at `+0234` (returns `retV0` with arbitrary post-frame `RPost`)
    have hRet234 : ∀ (rbE : MachineRegs) (retV0 : BitVec 128) (RPost : SepProp),
        rbE.sp = rb0.sp - 0xb0#64 →
        rbE.simd.v0 = retV0 →
        CalleeSavedPreserved rb0 { rbE with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x234#64)
          (CodeAtomLoaded floatscanAtom pl ∗ regsOwn rbE ∗
            StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗ RPost)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = retV0⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗ RPost := by
      intro rbE retV0 RPost hspE hv0E hcsE
      have hrbE : rbE = { rbE with sp := rb0.sp - 0xb0#64 } := by
        cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspE
      sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
      sym_steps 5
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xb0#64)
        (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (by simp [leBytes64_length]))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xa0#64)
        (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (by simp [leBytes64_length]))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x90#64)
        (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (by simp [leBytes64_length]))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x60#64)
        (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (by simp [leBytes64_length]))
      sep_apply (Entails.of_eq hJoin176)
      have hFree := stackBelow_free_uninit (sp := rb0.sp) (rem := cap - 0xb0) (frame := 0xb0) hsp_le
      rw [show cap - 0xb0 + 0xb0 = cap by omega] at hFree
      sep_apply (Entails.of_eq hFree)
      sym_bind_regs rbFin
      refine invFrame_reaches_ret_at (by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_fs _ _))
        (Entails.trans (bupd_intro _) (bupd_mono (Entails.trans ?_ (sepExists_intro _ rbFin))))
      refine pure_sepConj_intro_left ⟨{
          x19_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_fs _ _),
          x20_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_fs _ _),
          x21_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_fs _ _),
          x22_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_fs _ _),
          x23_eq := hcsE.x23_eq, x24_eq := hcsE.x24_eq, x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq,
          x27_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_fs _ _),
          x28_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_hi_fs _ _),
          x29_eq := by first | rfl | (dsimp only [rbFin]; exact word64_pair_lo_fs _ _),
          sp_eq := by first | rfl | (dsimp only [rbFin]; bv_omega),
          d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
          d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq }, hv0E⟩
          (by sep_perm)
    -- Shared EINVAL + `__shlim(f, 0)` + return 0 helper at `+0b48`
    have hAtB48 : ∀ (rbE : MachineRegs) (consOut : Nat),
        rbE.sp = rb0.sp - 0xb0#64 →
        rbE.x19 = f →
        CalleeSavedPreserved rb0 { rbE with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0xb48#64)
          (CodeAtomLoaded floatscanAtom pl ∗ C.hex.ctx ∗ ctxSh ∗ regsOwn rbE ∗
            StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 consOut)) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = 0#128⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 22#32) ∗ QSh ∗ P := by
      intro rbE consOut hspE hx19E hcsE
      have hrbE : rbE = { rbE with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19E, hspE⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
      have hCtxE : (CodeAtomLoaded floatscanAtom pl ∗ C.hex.ctx ∗ ctxSh) ⊢ C.hex.ctx := by sep_perm
      have hCtxS : (CodeAtomLoaded floatscanAtom pl ∗ C.hex.ctx ∗ ctxSh) ⊢ ctxSh := by sep_perm
      sym_call (AbiCallOk.mono_ctx hCtxE (C.hex.hErrno tp))
      have hcs1 := hcs
      sym_open_inv as ⟨hErrPtr⟩
      rw [hErrPtr]
      stack_frame split (rb0.sp - 0x50#64) [16, 16, 48]
      rw [show rb0.sp - 0x50#64 + 16#64 = rb0.sp - 0x40#64 by bv_omega,
        show rb0.sp - 0x50#64 + 32#64 = rb0.sp - 0x30#64 by bv_omega]
      sym_steps 7
      sym_call (AbiCallOk.mono_ctx hCtxS (hShlim consOut))
      have hcs2 := hcs
      sym_steps 2
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x40#64)
        (bs := leBytes128 0#128) (len := 16) (by simp))
      have hJoin80 : ptsToUninit (rb0.sp - 0x50#64) 16 ∗ ptsToUninit (rb0.sp - 0x40#64) 16 ∗
          ptsToUninit (rb0.sp - 0x30#64) 48 = ptsToUninit (rb0.sp - 0x50#64) 80 := by
        have s1 := ptsToUninit_split (rb0.sp - 0x50#64) 16 64 (by bv_omega)
        have s2 := ptsToUninit_split (rb0.sp - 0x40#64) 16 48 (by bv_omega)
        rw [show rb0.sp - 0x50#64 + BitVec.ofNat 64 16 = rb0.sp - 0x40#64 by bv_omega] at s1
        rw [show rb0.sp - 0x40#64 + BitVec.ofNat 64 16 = rb0.sp - 0x30#64 by bv_omega] at s2
        rw [s1, s2]
      sep_apply (Entails.of_eq hJoin80)
      sym_bind_regs rbRet
      exact Reaches.mono_pre (by rw [show BitVec.truncate 32 22#64 = 22#32 from rfl]; sep_frame)
        (hRet234 rbRet 0#128
          (ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 22#32) ∗ QSh ∗ P)
          rfl rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := hcsE.x23_eq,
            x24_eq := hcsE.x24_eq,
            x25_eq := hcsE.x25_eq,
            x26_eq := hcsE.x26_eq,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcs2.d8_eq.trans (hcs1.d8_eq.trans hcsE.d8_eq),
            d9_eq := hcs2.d9_eq.trans (hcs1.d9_eq.trans hcsE.d9_eq),
            d10_eq := hcs2.d10_eq.trans (hcs1.d10_eq.trans hcsE.d10_eq),
            d11_eq := hcs2.d11_eq.trans (hcs1.d11_eq.trans hcsE.d11_eq),
            d12_eq := hcs2.d12_eq.trans (hcs1.d12_eq.trans hcsE.d12_eq),
            d13_eq := hcs2.d13_eq.trans (hcs1.d13_eq.trans hcsE.d13_eq),
            d14_eq := hcs2.d14_eq.trans (hcs1.d14_eq.trans hcsE.d14_eq),
            d15_eq := hcs2.d15_eq.trans (hcs1.d15_eq.trans hcsE.d15_eq) })
    -- Shared unget-1 + EINVAL helper at `+0b34`
    have hAtB34 : ∀ (rbE : MachineRegs) (consCur : Nat),
        1 ≤ consCur →
        rbE.sp = rb0.sp - 0xb0#64 →
        rbE.x19 = f →
        CalleeSavedPreserved rb0 { rbE with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0xb34#64)
          (CodeAtomLoaded floatscanAtom pl ∗ C.hex.ctx ∗ ctxSh ∗ regsOwn rbE ∗
            StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 consCur)) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = 0#128⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 22#32) ∗ QSh ∗ P := by
      intro rbE consCur hGe1 hspE hx19E hcsE
      have hrbE : rbE = { rbE with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19E, hspE⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
      sym_steps 1
      sym_branch hShNeg
      · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
      · sym_steps 3
        rw [rpos_sub_k_fs rpos consCur 1 hGe1]
        sym_bind_regs rbB
        exact Reaches.mono_pre (by sep_perm)
          (hAtB48 rbB (consCur - 1) rfl rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := hcsE.x23_eq, x24_eq := hcsE.x24_eq, x25_eq := hcsE.x25_eq, x26_eq := hcsE.x26_eq,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsE.d8_eq, d9_eq := hcsE.d9_eq, d10_eq := hcsE.d10_eq, d11_eq := hcsE.d11_eq,
              d12_eq := hcsE.d12_eq, d13_eq := hcsE.d13_eq, d14_eq := hcsE.d14_eq, d15_eq := hcsE.d15_eq })
    -- Shared `inf` unget ladder at `+0b28` (`x1 = k ∈ {4, 5, 6, 7}`, `f->rpos = rpos + (cIdx + k + 1)`)
    have hAtB28 : ∀ (rbB : MachineRegs) (cIdx k : Nat) (infVal : BitVec 128),
        (k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) →
        rbB.sp = rb0.sp - 0xb0#64 →
        rbB.x1 = BitVec.ofNat 64 k →
        rbB.x19 = f →
        BitVec.truncate 32 rbB.x20 = pok →
        rbB.simd.v0 = infVal →
        CalleeSavedPreserved rb0 { rbB with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let res : FloatscanResult :=
          if pok ≠ 0#32 then { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
          else { retVal := 0#128, consumed := cIdx + k, errnoOpt := some 22#32, didResetShlim := true }
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0xb28#64)
          (CodeAtomLoaded floatscanAtom pl ∗ C.hex.ctx ∗ ctxSh ∗ regsOwn rbB ∗
            StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + k + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗
            tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
              (if res.didResetShlim then QSh
               else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                 ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                 ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro rbB cIdx k infVal hk hspB hx1B hx19B hx20B hv0B hcsB
      have hrbB : rbB = { rbB with x1 := BitVec.ofNat 64 k, x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbB; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx1B, hx19B, hspB⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbB))
      sym_steps 1
      by_cases hPok : pok = 0#32
      · subst hPok
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.getD]
        sym_steps! 1
        rw [hx20B, show (0#32 != BitVec.truncate 32 0#64) = false from rfl]
        simp only [Bool.false_eq_true, ↓reduceIte]
        sym_steps 1
        sym_bind_regs rb34
        have hSub : cIdx + k + 1 - 1 = cIdx + k := by omega
        exact Reaches.mono_pre (by sep_perm)
          (hAtB34 rb34 (cIdx + k + 1) (by omega) rfl rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := hcsB.x23_eq, x24_eq := hcsB.x24_eq, x25_eq := hcsB.x25_eq, x26_eq := hcsB.x26_eq,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsB.d8_eq, d9_eq := hcsB.d9_eq, d10_eq := hcsB.d10_eq, d11_eq := hcsB.d11_eq,
              d12_eq := hcsB.d12_eq, d13_eq := hcsB.d13_eq, d14_eq := hcsB.d14_eq, d15_eq := hcsB.d15_eq })
      · simp only [ne_eq, hPok, not_false_eq_true, ↓reduceIte, Option.getD, Bool.false_eq_true]
        sym_steps! 1
        rw [hx20B, show BitVec.truncate 32 0#64 = 0#32 from rfl, bne_iff_ne.mpr hPok]
        simp only [↓reduceIte]
        rcases hk with rfl | rfl | rfl | rfl
        · -- k = 4 -> unget 2 from cIdx + 5 -> cIdx + 3
          sym_steps 2
          sym_branch hShNeg
          · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
          · sym_steps 9
            rw [rpos_sub_k_fs rpos (cIdx + 4 + 1) 1 (by omega),
              rpos_sub_k_fs rpos (cIdx + 4 + 1 - 1) 1 (by omega),
              show cIdx + 4 + 1 - 1 - 1 = cIdx + 3 by omega]
            sym_bind_regs rbR
            exact Reaches.mono_pre (by sep_frame)
              (hRet234 rbR infVal _ rfl hv0B
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsB.x23_eq, x24_eq := hcsB.x24_eq, x25_eq := hcsB.x25_eq, x26_eq := hcsB.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsB.d8_eq, d9_eq := hcsB.d9_eq, d10_eq := hcsB.d10_eq, d11_eq := hcsB.d11_eq,
                  d12_eq := hcsB.d12_eq, d13_eq := hcsB.d13_eq, d14_eq := hcsB.d14_eq, d15_eq := hcsB.d15_eq })
        · -- k = 5 -> unget 3 from cIdx + 6 -> cIdx + 3
          sym_steps 2
          sym_branch hShNeg
          · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
          · sym_steps 14
            rw [rpos_sub_k_fs rpos (cIdx + 5 + 1) 3 (by omega), show cIdx + 5 + 1 - 3 = cIdx + 3 by omega]
            sym_bind_regs rbR
            exact Reaches.mono_pre (by sep_frame)
              (hRet234 rbR infVal _ rfl hv0B
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsB.x23_eq, x24_eq := hcsB.x24_eq, x25_eq := hcsB.x25_eq, x26_eq := hcsB.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsB.d8_eq, d9_eq := hcsB.d9_eq, d10_eq := hcsB.d10_eq, d11_eq := hcsB.d11_eq,
                  d12_eq := hcsB.d12_eq, d13_eq := hcsB.d13_eq, d14_eq := hcsB.d14_eq, d15_eq := hcsB.d15_eq })
        · -- k = 6 -> unget 4 from cIdx + 7 -> cIdx + 3
          sym_steps 2
          sym_branch hShNeg
          · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
          · sym_steps 20
            rw [rpos_sub_k_fs rpos (cIdx + 6 + 1) 4 (by omega), show cIdx + 6 + 1 - 4 = cIdx + 3 by omega]
            sym_bind_regs rbR
            exact Reaches.mono_pre (by sep_frame)
              (hRet234 rbR infVal _ rfl hv0B
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsB.x23_eq, x24_eq := hcsB.x24_eq, x25_eq := hcsB.x25_eq, x26_eq := hcsB.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsB.d8_eq, d9_eq := hcsB.d9_eq, d10_eq := hcsB.d10_eq, d11_eq := hcsB.d11_eq,
                  d12_eq := hcsB.d12_eq, d13_eq := hcsB.d13_eq, d14_eq := hcsB.d14_eq, d15_eq := hcsB.d15_eq })
        · -- k = 7 -> unget 5 from cIdx + 8 -> cIdx + 3
          sym_steps 2
          sym_branch hShNeg
          · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
          · sym_steps 20
            rw [rpos_sub_k_fs rpos (cIdx + 7 + 1) 5 (by omega), show cIdx + 7 + 1 - 5 = cIdx + 3 by omega]
            sym_bind_regs rbR
            exact Reaches.mono_pre (by sep_frame)
              (hRet234 rbR infVal _ rfl hv0B
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsB.x23_eq, x24_eq := hcsB.x24_eq, x25_eq := hcsB.x25_eq, x26_eq := hcsB.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsB.d8_eq, d9_eq := hcsB.d9_eq, d10_eq := hcsB.d10_eq, d11_eq := hcsB.d11_eq,
                  d12_eq := hcsB.d12_eq, d13_eq := hcsB.d13_eq, d14_eq := hcsB.d14_eq, d15_eq := hcsB.d15_eq })
    -- Shared `+09fc` qNaN return helper
    have hAt9fc : ∀ (rbN : MachineRegs) (consOut : Nat),
        rbN.sp = rb0.sp - 0xb0#64 →
        CalleeSavedPreserved rb0 { rbN with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x9fc#64)
          (CodeAtomLoaded floatscanAtom pl ∗
            ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN) ∗
            regsOwn rbN ∗ StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 consOut)) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = f128QNaN⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗
              (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 consOut)) ∗
               ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
               ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro rbN consOut hspN hcsN
      have hrbN : rbN = { rbN with sp := rb0.sp - 0xb0#64 } := by
        cases rbN; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact hspN
      sep_apply (Entails.of_eq (congrArg regsOwn hrbN))
      sym_steps 3
      sym_bind_regs rbR
      exact Reaches.mono_pre (by sep_frame)
        (hRet234 rbR f128QNaN _ rfl rfl
          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
            x23_eq := hcsN.x23_eq, x24_eq := hcsN.x24_eq, x25_eq := hcsN.x25_eq, x26_eq := hcsN.x26_eq,
            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            d8_eq := hcsN.d8_eq, d9_eq := hcsN.d9_eq, d10_eq := hcsN.d10_eq, d11_eq := hcsN.d11_eq,
            d12_eq := hcsN.d12_eq, d13_eq := hcsN.d13_eq, d14_eq := hcsN.d14_eq, d15_eq := hcsN.d15_eq })
    -- Shared `nan(...)` unget loop at `+03d8`
    have hNanUnget : ∀ (cIdx n : Nat) (hLt : n < 2 ^ 62) (rbU : MachineRegs),
        rbU.sp = rb0.sp - 0xb0#64 →
        rbU.x0 = rpos + BitVec.ofNat 64 (cIdx + 3 + n) →
        rbU.x19 = f →
        rbU.x21 = BitVec.ofNat 64 n →
        CalleeSavedPreserved rb0 { rbU with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x3d8#64)
          (CodeAtomLoaded floatscanAtom pl ∗
            ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN) ∗
            regsOwn rbU ∗ StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 3 + n))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = f128QNaN⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗
              (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 3))) ∗
               ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
               ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro cIdx n
      induction n with
      | zero =>
        intro _ rbU hspU hx0U hx19U hx21U hcsU
        have hrbU : rbU = { rbU with x0 := rpos + BitVec.ofNat 64 (cIdx + 3 + 0), x19 := f, x21 := 0#64, sp := rb0.sp - 0xb0#64 } := by
          cases rbU; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0U, hx19U, hx21U, hspU⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrbU))
        sym_steps 4
        sym_bind_regs rbN
        exact Reaches.mono_pre (by simp only [Nat.add_zero]; sep_perm)
          (hAt9fc rbN (cIdx + 3) rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := hcsU.x23_eq, x24_eq := hcsU.x24_eq, x25_eq := hcsU.x25_eq, x26_eq := hcsU.x26_eq,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsU.d8_eq, d9_eq := hcsU.d9_eq, d10_eq := hcsU.d10_eq, d11_eq := hcsU.d11_eq,
              d12_eq := hcsU.d12_eq, d13_eq := hcsU.d13_eq, d14_eq := hcsU.d14_eq, d15_eq := hcsU.d15_eq })
      | succ n ih =>
        intro hLt rbU hspU hx0U hx19U hx21U hcsU
        have hrbU : rbU = { rbU with x0 := rpos + BitVec.ofNat 64 (cIdx + 3 + (n + 1)), x19 := f, x21 := BitVec.ofNat 64 (n + 1), sp := rb0.sp - 0xb0#64 } := by
          cases rbU; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx0U, hx19U, hx21U, hspU⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrbU))
        sym_steps 3
        have hSubX21 : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
        have hCmnNe : (BitVec.ofNat 64 n + 1#64 == 0#64) = false := by
          rw [beq_eq_false_iff_ne]; intro h
          have := congrArg BitVec.toNat h
          simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; omega
        rw [hSubX21]
        sym_branch hDone
        sym_steps 2
        rw [rpos_sub_k_fs rpos (cIdx + 3 + (n + 1)) 1 (by omega),
          show cIdx + 3 + (n + 1) - 1 = cIdx + 3 + n by omega]
        sym_bind_regs rbU'
        exact Reaches.mono_pre (by sep_perm)
          (ih (by omega) rbU' rfl rfl rfl rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := hcsU.x23_eq, x24_eq := hcsU.x24_eq, x25_eq := hcsU.x25_eq, x26_eq := hcsU.x26_eq,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsU.d8_eq, d9_eq := hcsU.d9_eq, d10_eq := hcsU.d10_eq, d11_eq := hcsU.d11_eq,
              d12_eq := hcsU.d12_eq, d13_eq := hcsU.d13_eq, d14_eq := hcsU.d14_eq, d15_eq := hcsU.d15_eq })
    -- Shared `nan(...)` sequence loop at `+037c`
    have hNanLoop : ∀ (cIdx rem cnt : Nat),
        bs.length - (cIdx + 4 + cnt) = rem →
        0#8 ∈ bs.drop (cIdx + 4 + cnt) →
        ∀ (rbL : MachineRegs),
          rbL.sp = rb0.sp - 0xb0#64 →
          rbL.x19 = f →
          BitVec.truncate 32 rbL.x20 = pok →
          rbL.x21 = BitVec.ofNat 64 (cnt + 1) →
          CalleeSavedPreserved rb0 { rbL with
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
          let (okParen, seqLen) := floatscanNanSeq cnt (bs.drop (cIdx + 4 + cnt))
          let res : FloatscanResult :=
            if okParen then { retVal := f128QNaN, consumed := cIdx + 4 + seqLen, errnoOpt := none, didResetShlim := false }
            else if pok ≠ 0#32 then { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
            else { retVal := 0#128, consumed := cIdx + 3 + seqLen, errnoOpt := some 22#32, didResetShlim := true }
          Reaches onExit (pl.atomAddr floatscanAtom.id + 0x37c#64)
            (CodeAtomLoaded floatscanAtom pl ∗
              ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN) ∗
              C.hex.ctx ∗ ctxSh ∗ regsOwn rbL ∗
              StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
              ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
              ptsToUninit (rb0.sp - 0x80#64) 32 ∗
              ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
              ptsToUninit (rb0.sp - 0x50#64) 80 ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 4 + cnt))) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
            fun pc' =>
              ⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
                (if res.didResetShlim then QSh
                 else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                   ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                   ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro cIdx rem
      induction rem with
      | zero =>
        intro cnt hRem hZ
        exfalso; have := mem_zero_drop_lt_fs bs (cIdx + 4 + cnt) hZ; omega
      | succ rem ih =>
        intro cnt hRem hZ rbL hspL hx19L hx20L hx21L hcsL
        have hLt : cIdx + 4 + cnt < bs.length := mem_zero_drop_lt_fs bs (cIdx + 4 + cnt) hZ
        let b := bs[cIdx + 4 + cnt]'hLt
        have hCons : bs.drop (cIdx + 4 + cnt) = b :: bs.drop (cIdx + 4 + cnt + 1) := List.drop_eq_getElem_cons hLt
        rw [hCons]; dsimp only [floatscanNanSeq]
        have hrbL : rbL = { rbL with x19 := f, x21 := BitVec.ofNat 64 (cnt + 1), sp := rb0.sp - 0xb0#64 } := by
          cases rbL; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19L, hx21L, hspL⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrbL))
        sym_steps 4
        sym_branch hEqShend
        · exfalso; exact hNoShend (cIdx + 4 + cnt) hLt (by simpa using hEqShend)
        · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 4 + cnt) hLt hbd)
          sym_open_inv as ⟨Rbuf, hRestoreBuf⟩
          sym_steps 6
          sep_apply hRestoreBuf
          sym_steps! 1
          rw [show BitVec.truncate 32 0x30#64 = 0x30#32 from rfl,
            show BitVec.truncate 32 0x41#64 = 0x41#32 from rfl,
            show BitVec.truncate 32 0x19#64 = 0x19#32 from rfl,
            show BitVec.truncate 32 0x09#64 = 0x09#32 from rfl]
          -- Case split on first `b.ls +0378` (alnum check)
          sym_branch hAlnum
          · have hSeqT : isNanSeqByte b = true := nan_seq_first_ls_fs b hAlnum
            simp only [hSeqT, ↓reduceIte]
            sym_steps 1
            have hNextIdx : cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) := by omega
            have hBNe0 : b ≠ 0#8 := by intro h0; rw [h0] at hSeqT; exact absurd hSeqT (by decide)
            have hZ' : 0#8 ∈ bs.drop (cIdx + 4 + (cnt + 1)) := by
              rw [← hNextIdx]; exact mem_zero_drop_succ_fs hLt hZ hBNe0
            rw [hNextIdx]
            sym_bind_regs rbL'
            exact Reaches.mono_pre (by sep_perm)
              (ih (cnt + 1) (by omega) hZ' rbL' rfl rfl hx20L
                (by dsimp only [rbL']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                  d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
          · sym_steps 1
            sym_branch hUnder
            · have hBEq5f : b = 0x5f#8 := by
                have h1 : BitVec.zeroExtend 32 b = BitVec.zeroExtend 32 0x5f#8 := by simpa using hUnder
                exact (byte_zext32_eq_iff_fs _ _).mp h1
              have hSeqT : isNanSeqByte b = true := by rw [hBEq5f]; decide
              simp only [hSeqT, ↓reduceIte]
              sym_steps 1
              have hNextIdx : cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) := by omega
              have hZ' : 0#8 ∈ bs.drop (cIdx + 4 + (cnt + 1)) := by
                rw [← hNextIdx]; exact mem_zero_drop_succ_fs hLt hZ (by change b ≠ 0#8; rw [hBEq5f]; decide)
              rw [hNextIdx]
              sym_bind_regs rbL'
              exact Reaches.mono_pre (by sep_perm)
                (ih (cnt + 1) (by omega) hZ' rbL' rfl rfl hx20L
                  (by dsimp only [rbL']; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add])
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                    d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
            · have hBNe5f : b ≠ 0x5f#8 := by
                intro heq; change bs[cIdx + 4 + cnt]'hLt = 0x5f#8 at heq; rw [heq] at hUnder; exact absurd hUnder (by decide)
              have hSeqF : isNanSeqByte b = false := by
                have h := nan_seq_ccmp_cond_fs b
                dsimp only [b] at h ⊢
                rw [hAlnum, show (bs[cIdx + 4 + cnt]'hLt == 0x5f#8) = false from beq_eq_false_iff_ne.mpr hBNe5f] at h
                exact h.symm
              simp only [hSeqF, Bool.false_eq_true, ↓reduceIte]
              sym_steps 1
              sym_branch hClose
              · have hBEq29 : b = 0x29#8 := by
                  have h1 : BitVec.zeroExtend 32 b = BitVec.zeroExtend 32 0x29#8 := by simpa using hClose
                  exact (byte_zext32_eq_iff_fs _ _).mp h1
                simp only [hBEq29, ↓reduceIte, Option.getD, Bool.false_eq_true]
                sym_bind_regs rbN
                exact Reaches.mono_pre (by rw [show cIdx + 4 + cnt + 1 = cIdx + 4 + (cnt + 1) by omega]; sep_frame)
                  (hAt9fc rbN (cIdx + 4 + (cnt + 1)) rfl
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                      d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
              · have hBNe29 : b ≠ 0x29#8 := by
                  intro heq; change bs[cIdx + 4 + cnt]'hLt = 0x29#8 at heq; rw [heq] at hClose; exact absurd hClose (by decide)
                simp only [hBNe29, ↓reduceIte, Bool.false_eq_true]
                sym_steps 1
                sym_branch hShNeg
                · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
                · sym_steps 3
                  rw [rpos_sub_k_fs rpos (cIdx + 4 + cnt + 1) 1 (by omega),
                    show cIdx + 4 + cnt + 1 - 1 = cIdx + 3 + (cnt + 1) by omega]
                  sym_branch hPokZ
                  · have hPok0 : pok = 0#32 := by rw [← hx20L]; simpa using hPokZ
                    subst hPok0
                    simp only [ne_eq, not_true_eq_false, ↓reduceIte, Option.getD]
                    sym_bind_regs rbB
                    exact Reaches.mono_pre (by sep_frame)
                      (hAtB48 rbB (cIdx + 3 + (cnt + 1)) rfl rfl
                        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                          x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                          d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                          d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
                  · have hPokNe : pok ≠ 0#32 := by rw [← hx20L]; simpa using hPokZ
                    simp only [ne_eq, hPokNe, not_false_eq_true, ↓reduceIte, Option.getD, Bool.false_eq_true]
                    sym_bind_regs rbU
                    exact Reaches.mono_pre (by sep_frame)
                      (hNanUnget cIdx (cnt + 1) (by omega) rbU rfl rfl rfl rfl
                        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                          x23_eq := hcsL.x23_eq, x24_eq := hcsL.x24_eq, x25_eq := hcsL.x25_eq, x26_eq := hcsL.x26_eq,
                          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                          d8_eq := hcsL.d8_eq, d9_eq := hcsL.d9_eq, d10_eq := hcsL.d10_eq, d11_eq := hcsL.d11_eq,
                          d12_eq := hcsL.d12_eq, d13_eq := hcsL.d13_eq, d14_eq := hcsL.d14_eq, d15_eq := hcsL.d15_eq })
    -- Shared `decfloat` tail-call helper at `+0318`
    have hTailDec : ∀ (rbD : MachineRegs) (cIdx : Nat) (c0 : BitVec 8) (sign : BitVec 32),
        (c0 ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + 1)) →
        cIdx + 1 ≤ bs.length →
        rbD.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbD.x1 = BitVec.zeroExtend 32 c0 →
        rbD.x19 = f →
        BitVec.truncate 32 rbD.x20 = pok →
        BitVec.truncate 32 rbD.x21 = bits →
        BitVec.truncate 32 rbD.x22 = emin →
        BitVec.truncate 32 rbD.x27 = sign →
        CalleeSavedPreserved rb0 { rbD with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let dr := decfloatPure ops (bs.drop (cIdx + 1)) c0 bits emin sign pok
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x318#64)
          (CodeAtomLoaded floatscanAtom pl ∗ C.ctxDec ∗ ctxSh ∗ regsOwn rbD ∗
            StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = dr.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (dr.errnoOpt.getD oldErrno)) ∗
              (if dr.didResetShlim then QSh
               else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + dr.consumed))) ∗
                 ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                 ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro rbD cIdx c0 sign hZ1 hLe1 hspD hx1D hx19D hx20D hx21D hx22D hx27D hcsD
      have hrbD : rbD = { rbD with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbD; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19D, hspD⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbD))
      sym_steps 9
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xb0#64)
        (bs := leBytes64 rb0.x29 ++ leBytes64 rb0.x30) (len := 16) (by simp [leBytes64_length]))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0xa0#64)
        (bs := leBytes64 rb0.x19 ++ leBytes64 rb0.x20) (len := 16) (by simp [leBytes64_length]))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x90#64)
        (bs := leBytes64 rb0.x21 ++ leBytes64 rb0.x22) (len := 16) (by simp [leBytes64_length]))
      sep_apply (stackFrame_ptsTo_to_uninit_len (addr := rb0.sp - 0x60#64)
        (bs := leBytes64 rb0.x27 ++ leBytes64 rb0.x28) (len := 16) (by simp [leBytes64_length]))
      sep_apply (Entails.of_eq hJoin176)
      have hFree := stackBelow_free_uninit (sp := rb0.sp) (rem := cap - 0xb0) (frame := 0xb0) hsp_le
      rw [show cap - 0xb0 + 0xb0 = cap by omega] at hFree
      sep_apply (Entails.of_eq hFree)
      sym_steps 1
      sym_bind_regs rbDec
      have hDecSp : rbDec.sp = rb0.sp := by dsimp only [rbDec]
      have hDecX30 : rbDec.x30 = rb0.x30 := by dsimp only [rbDec]
      have hDecCs : CalleeSavedPreserved rb0 rbDec :=
        { x19_eq := by dsimp only [rbDec]; first | rfl | exact word64_pair_lo_fs _ _,
          x20_eq := by dsimp only [rbDec]; first | rfl | exact word64_pair_hi_fs _ _,
          x21_eq := by dsimp only [rbDec]; first | rfl | exact word64_pair_lo_fs _ _,
          x22_eq := by dsimp only [rbDec]; first | rfl | exact word64_pair_hi_fs _ _,
          x23_eq := hcsD.x23_eq, x24_eq := hcsD.x24_eq, x25_eq := hcsD.x25_eq, x26_eq := hcsD.x26_eq,
          x27_eq := by dsimp only [rbDec]; first | rfl | exact word64_pair_lo_fs _ _,
          x28_eq := by dsimp only [rbDec]; first | rfl | exact word64_pair_hi_fs _ _,
          x29_eq := by dsimp only [rbDec],
          sp_eq := hDecSp,
          d8_eq := hcsD.d8_eq, d9_eq := hcsD.d9_eq, d10_eq := hcsD.d10_eq, d11_eq := hcsD.d11_eq,
          d12_eq := hcsD.d12_eq, d13_eq := hcsD.d13_eq, d14_eq := hcsD.d14_eq, d15_eq := hcsD.d15_eq }
      have hCall := C.hDecfloat f rpos shend shlim tp c0 bits emin sign pok dqBuf dqShend dqShlim bs cIdx oldErrno PSh QSh hShlim
        rbDec cap (by rw [hDecSp]; exact hsp0) hCapDec
      dsimp only [decfloatSpec, decfloatAddr] at hCall
      have hPrePure :
          rbDec.x0 = f ∧ BitVec.truncate 32 rbDec.x1 = BitVec.zeroExtend 32 c0 ∧
          BitVec.truncate 32 rbDec.x2 = bits ∧ BitVec.truncate 32 rbDec.x3 = emin ∧
          BitVec.truncate 32 rbDec.x4 = sign ∧ BitVec.truncate 32 rbDec.x5 = pok ∧
          shlim.msb = false ∧
          24 ≤ bits.toInt ∧ bits.toInt ≤ 113 ∧
          -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0 ∧
          (c0 ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + 1)) ∧
          cIdx + 1 ≤ bs.length ∧
          rpos.toNat + bs.length ≤ 2 ^ 64 ∧
          bs.length < 2 ^ 62 ∧
          (∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend) := by
        refine ⟨rfl, hx1D, ?_, ?_, ?_, ?_, hshlim, hBitsBd.1, hBitsBd.2, hEminBd.1, hEminBd.2, hZ1, hLe1, hbd, hLen, hNoShend⟩
        · dsimp only [rbDec]; simp [BitVec.truncate, BitVec.zeroExtend, ← hx21D]
        · dsimp only [rbDec]; simp [BitVec.truncate, BitVec.zeroExtend, ← hx22D]
        · dsimp only [rbDec]; simp [BitVec.truncate, BitVec.zeroExtend, ← hx27D]
        · dsimp only [rbDec]; simp [BitVec.truncate, BitVec.zeroExtend, ← hx20D]
      have hFramed := Reaches.frame (R := CodeAtomLoaded floatscanAtom pl ∗ P) hCall
      refine Reaches.mono_pre (by
        rw [hDecSp]
        refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
          (Entails.trans (sepConj_mono (pure_intro hPrePure) (Entails.refl _)) (by sep_perm)))
        (Reaches.mono_post ?_ hFramed)
      intro pc'
      refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _))
        (Entails.trans (sepConj_mono (Entails.refl _) (Entails.of_eq (sepExists_sepConj_left _ _))) ?_)
      rw [hDecX30]
      refine sepConj_mono (Entails.refl _) (sepExists_mono fun rb' => ?_)
      refine Entails.trans (by sep_perm : _ ⊢ ⌜CalleeSavedPreserved rbDec rb'⌝ ∗ ⌜rb'.simd.v0 = (decfloatPure ops (bs.drop (cIdx + 1)) c0 bits emin sign pok).retVal⌝ ∗ _) ?_
      refine pure_sepConj_elim_left fun hcsFin => pure_sepConj_elim_left fun hv0Fin => ?_
      refine Entails.trans (by sep_perm : _ ⊢ emp ∗ _)
        (sepConj_mono (pure_intro ⟨hDecCs.trans hcsFin, hv0Fin⟩) (by rw [hDecSp]; sep_perm))
    -- =========================================================================
    -- Post-Sign Dispatch at `+0110` (`inf`, `nan`, `0x`, decimal)
    -- =========================================================================
    have hAfterSign : ∀ (rbA : MachineRegs) (cIdx : Nat) (c0 : BitVec 8) (sign : BitVec 32) (infVal : BitVec 128),
        cIdx + 1 ≤ bs.length →
        (c0 ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + 1)) →
        rbA.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbA.x1 = BitVec.zeroExtend 32 c0 →
        rbA.x19 = f →
        BitVec.truncate 32 rbA.x20 = pok →
        BitVec.truncate 32 rbA.x21 = bits →
        BitVec.truncate 32 rbA.x22 = emin →
        BitVec.truncate 32 rbA.x27 = sign →
        rbA.simd.v0 = infVal →
        CalleeSavedPreserved rb0 { rbA with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let rest1 := bs.drop (cIdx + 1)
        let lo0 := c0 ||| 0x20#8
        let res : FloatscanResult :=
          if lo0 = 0x69#8 then
            match rest1 with
            | c1 :: c2 :: rest3 =>
              if (c1 ||| 0x20#8) = 0x6e#8 ∧ (c2 ||| 0x20#8) = 0x66#8 then
                match rest3 with
                | c3 :: rest4 =>
                  if (c3 ||| 0x20#8) = 0x69#8 then
                    match rest4 with
                    | c4 :: rest5 =>
                      if (c4 ||| 0x20#8) = 0x6e#8 then
                        match rest5 with
                        | c5 :: rest6 =>
                          if (c5 ||| 0x20#8) = 0x69#8 then
                            match rest6 with
                            | c6 :: rest7 =>
                              if (c6 ||| 0x20#8) = 0x74#8 then
                                match rest7 with
                                | c7 :: _ =>
                                  if (c7 ||| 0x20#8) = 0x79#8 then
                                    { retVal := infVal, consumed := cIdx + 8, errnoOpt := none, didResetShlim := false }
                                  else if pok ≠ 0#32 then
                                    { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                                  else
                                    { retVal := 0#128, consumed := cIdx + 7, errnoOpt := some 22#32, didResetShlim := true }
                                | [] => { retVal := 0#128, consumed := cIdx + 7, errnoOpt := some 22#32, didResetShlim := true }
                              else if pok ≠ 0#32 then
                                { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                              else
                                { retVal := 0#128, consumed := cIdx + 6, errnoOpt := some 22#32, didResetShlim := true }
                            | [] => { retVal := 0#128, consumed := cIdx + 6, errnoOpt := some 22#32, didResetShlim := true }
                          else if pok ≠ 0#32 then
                            { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                          else
                            { retVal := 0#128, consumed := cIdx + 5, errnoOpt := some 22#32, didResetShlim := true }
                        | [] => { retVal := 0#128, consumed := cIdx + 5, errnoOpt := some 22#32, didResetShlim := true }
                      else if pok ≠ 0#32 then
                        { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                      else
                        { retVal := 0#128, consumed := cIdx + 4, errnoOpt := some 22#32, didResetShlim := true }
                    | [] => { retVal := 0#128, consumed := cIdx + 4, errnoOpt := some 22#32, didResetShlim := true }
                  else
                    { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                | [] => { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
              else if (c1 ||| 0x20#8) ≠ 0x6e#8 then
                { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
              else
                { retVal := 0#128, consumed := cIdx + 2, errnoOpt := some 22#32, didResetShlim := true }
            | _ => { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
          else if lo0 = 0x6e#8 then
            match rest1 with
            | c1 :: c2 :: rest3 =>
              if (c1 ||| 0x20#8) = 0x61#8 ∧ (c2 ||| 0x20#8) = 0x6e#8 then
                match rest3 with
                | c3 :: rest4 =>
                  if c3 = 0x28#8 then
                    let (okParen, seqLen) := floatscanNanSeq 0 rest4
                    if okParen then
                      { retVal := f128QNaN, consumed := cIdx + 4 + seqLen, errnoOpt := none, didResetShlim := false }
                    else if pok ≠ 0#32 then
                      { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                    else
                      { retVal := 0#128, consumed := cIdx + 3 + seqLen, errnoOpt := some 22#32, didResetShlim := true }
                  else
                    { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                | [] => { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
              else if (c1 ||| 0x20#8) ≠ 0x61#8 then
                { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
              else
                { retVal := 0#128, consumed := cIdx + 2, errnoOpt := some 22#32, didResetShlim := true }
            | _ => { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
          else if c0 = 0x30#8 then
            match rest1 with
            | c1 :: rest2 =>
              if (c1 ||| 0x20#8) = 0x78#8 then
                let hr := floatscanHexPure ops rest2 bits emin sign pok
                { hr with consumed := cIdx + hr.consumed }
              else
                let dr := decfloatPure ops rest1 c0 bits emin sign pok
                { dr with consumed := cIdx + dr.consumed }
            | [] =>
              let dr := decfloatPure ops [] c0 bits emin sign pok
              { dr with consumed := cIdx + dr.consumed }
          else
            let dr := decfloatPure ops rest1 c0 bits emin sign pok
            { dr with consumed := cIdx + dr.consumed }
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x110#64)
          (floatscanHexParseCodeCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
            ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN) ∗
            C.hex.ctx ∗ C.ctxDec ∗ ctxSh ∗ regsOwn rbA ∗
            StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
              (if res.didResetShlim then QSh
               else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                 ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                 ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro rbA cIdx c0 sign infVal hLe1 hZ1 hspA hx1A hx19A hx20A hx21A hx22A hx27A hv0A hcsA
      have hrbA : rbA = { rbA with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbA; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19A, hspA⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbA))
      sym_steps 2
      have hOr0 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rbA.x1) ||| 0x2000000020#64) =
          BitVec.zeroExtend 32 (c0 ||| 0x20#8) := by rw [hx1A]; exact trunc32_or_imm20_fs c0
      rw [hOr0]
      sym_branch hNeI
      · -- Not `'i'`/`'I'` -> `+0a7c`: test `'n'`/`'N'`
        have hLoNeI : (c0 ||| 0x20#8) ≠ 0x69#8 := by
          intro h; rw [h] at hNeI; exact absurd hNeI (by decide)
        simp only [hLoNeI, ↓reduceIte]
        sym_steps 1
        sym_branch hNeN
        · -- Neither `'i'` nor `'n'` -> `+02d4`: test `'0'` (`0x30`)
          have hLoNeN : (c0 ||| 0x20#8) ≠ 0x6e#8 := by
            intro h; rw [h] at hNeN; exact absurd hNeN (by decide)
          simp only [hLoNeN, ↓reduceIte]
          sym_steps 1
          sym_branch hNe0
          · -- Not `'0'` -> `+0318` tail-call `decfloat`
            have hCNe0 : c0 ≠ 0x30#8 := by
              intro h; rw [hx1A, h] at hNe0; exact absurd hNe0 (by decide)
            simp only [hCNe0, ↓reduceIte]
            sym_bind_regs rbD
            exact Reaches.mono_pre (by sep_frame)
              (hTailDec rbD cIdx c0 sign hZ1 hLe1 rfl hx1A rfl hx20A hx21A hx22A hx27A
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                  d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
          · -- `c0 = '0'` (`+02dc`): read `c1` and check `'x'`/`'X'`
            have hCEq0 : c0 = 0x30#8 := by
              have h1 : BitVec.zeroExtend 32 c0 = BitVec.zeroExtend 32 0x30#8 := by rw [← hx1A]; simpa using hNe0
              exact (byte_zext32_eq_iff_fs _ _).mp h1
            have hZ1' : 0#8 ∈ bs.drop (cIdx + 1) := hZ1 (by rw [hCEq0]; decide)
            have hLt1 : cIdx + 1 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 1) hZ1'
            let c1 := bs[cIdx + 1]'hLt1
            have hDrop1 : bs.drop (cIdx + 1) = c1 :: bs.drop (cIdx + 2) := List.drop_eq_getElem_cons hLt1
            rw [hDrop1]; simp only [hCEq0, ↓reduceIte]
            sym_steps 3
            sym_branch hEqShend
            · exfalso; exact hNoShend (cIdx + 1) hLt1 (by simpa using hEqShend)
            · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 1) hLt1 hbd)
              sym_open_inv as ⟨Rbuf, hRestoreBuf⟩
              sym_steps 5
              sep_apply hRestoreBuf
              rw [trunc32_zext64_or_imm20_fs]
              sym_branch hEqX
              · -- `"0x"` / `"0X"` -> `+0404` (`floatscan_hex_404_ok`!)
                have hC1X : (c1 ||| 0x20#8) = 0x78#8 := by
                  have h1 : BitVec.zeroExtend 32 (c1 ||| 0x20#8) = BitVec.zeroExtend 32 0x78#8 := by simpa using hEqX
                  exact (byte_zext32_eq_iff_fs _ _).mp h1
                simp only [hC1X, ↓reduceIte]
                have hZ2 : 0#8 ∈ bs.drop (cIdx + 2) :=
                  mem_zero_drop_succ_fs hLt1 hZ1' (by intro h0; change bs[cIdx + 1]'hLt1 ||| 0x20#8 = 0x78#8 at hC1X; rw [h0] at hC1X; exact absurd hC1X (by decide))
                sym_bind_regs rbH
                have hPc404 : pl.atomAddr floatscanAtom.id + 0x404#64 = pl.symAddr "__floatscan" + 0x404#64 := by rw [hSym]
                rw [hPc404]
                have hHex := floatscan_hex_404_ok onExit pl hPlHP C.hex f rpos shend shlim tp
                  dqBuf dqShend dqShlim bs bits emin sign pok oldErrno hEminBd hshlim hbd hLen hNoShend
                  rb0 rbH hsp0 hsp_le (cap - 0xb0) hCapHex PSh QSh P hShlim cIdx hZ2
                  rfl rfl hx20A hx21A hx22A hx27A
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                    d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
                rw [show cap - 0xb0 + 0xb0 = cap by omega] at hHex
                exact Reaches.mono_pre (by rw [show cIdx + 1 + 1 = cIdx + 2 by omega]; sep_frame)
                  (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by
                    unfold hexPostPred; sep_perm)) hHex)
              · -- Not `'x'`/`'X'` -> unget `c1` (`+0304..+0314`) and tail-call `decfloat` (`+0318`)
                have hC1NeX : (c1 ||| 0x20#8) ≠ 0x78#8 := by
                  intro h; rw [h] at hEqX; exact absurd hEqX (by decide)
                simp only [hC1NeX, ↓reduceIte]
                sym_steps 1
                sym_branch hShNeg
                · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
                · sym_steps 3
                  rw [rpos_sub_k_fs rpos (cIdx + 1 + 1) 1 (by omega), show cIdx + 1 + 1 - 1 = cIdx + 1 by omega]
                  sym_bind_regs rbD
                  have hTd := hTailDec rbD cIdx 0x30#8 sign (fun _ => hZ1') hLe1 rfl (by rw [hx1A, hCEq0]) rfl hx20A hx21A hx22A hx27A
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                      d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
                  rw [hDrop1] at hTd
                  exact Reaches.mono_pre (by sep_frame) hTd
        · -- `'n'`/`'N'` (`+0a84`): parse `"an"` + optional `"(...)"`
          have hLoEqN : (c0 ||| 0x20#8) = 0x6e#8 := by
            have h1 : BitVec.zeroExtend 32 (c0 ||| 0x20#8) = BitVec.zeroExtend 32 0x6e#8 := by simpa using hNeN
            exact (byte_zext32_eq_iff_fs _ _).mp h1
          have hZ1' : 0#8 ∈ bs.drop (cIdx + 1) := hZ1 (by intro h0; rw [h0] at hLoEqN; exact absurd hLoEqN (by decide))
          have hLt1 : cIdx + 1 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 1) hZ1'
          let c1 := bs[cIdx + 1]'hLt1
          have hDrop1 : bs.drop (cIdx + 1) = c1 :: bs.drop (cIdx + 2) := List.drop_eq_getElem_cons hLt1
          simp only [hLoEqN, ↓reduceIte]
          sym_steps 3
          sym_branch hEqShend1
          · exfalso; exact hNoShend (cIdx + 1) hLt1 (Eq.symm (by simpa using hEqShend1))
          · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 1) hLt1 hbd)
            sym_open_inv as ⟨Rbuf1, hRestore1⟩
            sym_steps 5
            sep_apply hRestore1
            rw [trunc32_zext64_or_imm20_fs]
            sym_branch hNeA
            · have hC1NeA : (c1 ||| 0x20#8) ≠ 0x61#8 := by intro h; rw [h] at hNeA; exact absurd hNeA (by decide)
              have hResN1 :
                  (match bs.drop (cIdx + 1) with
                   | c1 :: c2 :: rest3 =>
                     if (c1 ||| 0x20#8) = 0x61#8 ∧ (c2 ||| 0x20#8) = 0x6e#8 then
                       match rest3 with
                       | c3 :: rest4 =>
                         if c3 = 0x28#8 then
                           let (okParen, seqLen) := floatscanNanSeq 0 rest4
                           if okParen then { retVal := f128QNaN, consumed := cIdx + 4 + seqLen, errnoOpt := none, didResetShlim := false }
                           else if pok ≠ 0#32 then { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                           else { retVal := 0#128, consumed := cIdx + 3 + seqLen, errnoOpt := some 22#32, didResetShlim := true }
                         else { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                       | [] => { retVal := f128QNaN, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                     else if (c1 ||| 0x20#8) ≠ 0x61#8 then { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
                     else { retVal := 0#128, consumed := cIdx + 2, errnoOpt := some 22#32, didResetShlim := true }
                   | _ => ({ retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true } : FloatscanResult)) =
                  ({ retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true } : FloatscanResult) := by
                rw [hDrop1]; cases bs.drop (cIdx + 2) with
                | nil => rfl
                | cons c2 r3 => simp [hC1NeA]
              rw [hResN1]; simp only [Option.getD, ↓reduceIte]
              sym_bind_regs rb34
              exact Reaches.mono_pre (by sep_frame)
                (hAtB34 rb34 (cIdx + 1 + 1) (by omega) rfl rfl
                  { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                    x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                    x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                    d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                    d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
            · have hC1EqA : (c1 ||| 0x20#8) = 0x61#8 := by
                have h1 : BitVec.zeroExtend 32 (c1 ||| 0x20#8) = BitVec.zeroExtend 32 0x61#8 := by simpa using hNeA
                exact (byte_zext32_eq_iff_fs _ _).mp h1
              have hZ2 : 0#8 ∈ bs.drop (cIdx + 2) :=
                mem_zero_drop_succ_fs hLt1 hZ1' (by intro h0; change bs[cIdx + 1]'hLt1 ||| 0x20#8 = 0x61#8 at hC1EqA; rw [h0] at hC1EqA; exact absurd hC1EqA (by decide))
              have hLt2 : cIdx + 2 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 2) hZ2
              let c2 := bs[cIdx + 2]'hLt2
              have hDrop2 : bs.drop (cIdx + 2) = c2 :: bs.drop (cIdx + 3) := List.drop_eq_getElem_cons hLt2
              rw [hDrop1, hDrop2]
              rw [show cIdx + 1 + 1 = cIdx + 2 by omega]
              sym_steps 3
              sym_branch hEqShend2
              · exfalso; exact hNoShend (cIdx + 2) hLt2 (Eq.symm (by simpa using hEqShend2))
              · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 2) hLt2 hbd)
                sym_open_inv as ⟨Rbuf2, hRestore2⟩
                sym_steps 5
                sep_apply hRestore2
                rw [trunc32_zext64_or_imm20_fs]
                sym_branch hNeN2
                · have hC2NeN : (c2 ||| 0x20#8) ≠ 0x6e#8 := by intro h; rw [h] at hNeN2; exact absurd hNeN2 (by decide)
                  simp only [hC1EqA, hC2NeN, and_false, ↓reduceIte, ne_eq, not_true_eq_false, Option.getD]
                  sym_bind_regs rb34
                  exact Reaches.mono_pre (by sep_frame)
                    (hAtB34 rb34 (cIdx + 2 + 1) (by omega) rfl rfl
                      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                        x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                        d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                        d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
                · have hC2EqN : (c2 ||| 0x20#8) = 0x6e#8 := by
                    have h1 : BitVec.zeroExtend 32 (c2 ||| 0x20#8) = BitVec.zeroExtend 32 0x6e#8 := by simpa using hNeN2
                    exact (byte_zext32_eq_iff_fs _ _).mp h1
                  have hZ3 : 0#8 ∈ bs.drop (cIdx + 3) :=
                    mem_zero_drop_succ_fs hLt2 hZ2 (by intro h0; change bs[cIdx + 2]'hLt2 ||| 0x20#8 = 0x6e#8 at hC2EqN; rw [h0] at hC2EqN; exact absurd hC2EqN (by decide))
                  have hLt3 : cIdx + 3 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 3) hZ3
                  let c3 := bs[cIdx + 3]'hLt3
                  have hDrop3 : bs.drop (cIdx + 3) = c3 :: bs.drop (cIdx + 4) := List.drop_eq_getElem_cons hLt3
                  rw [hDrop3]; simp only [hC1EqA, hC2EqN, and_self, ↓reduceIte]
                  rw [show cIdx + 2 + 1 = cIdx + 3 by omega]
                  sym_steps 3
                  sym_branch hEqShend3
                  · exfalso; exact hNoShend (cIdx + 3) hLt3 (Eq.symm (by simpa using hEqShend3))
                  · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 3) hLt3 hbd)
                    sym_open_inv as ⟨Rbuf3, hRestore3⟩
                    sym_steps 6
                    sep_apply hRestore3
                    rw [show cIdx + 3 + 1 = cIdx + 4 by omega]
                    by_cases hC3 : c3 = 0x28#8
                    · -- `nan(` -> enter `hNanLoop` at `+037c`
                      have hZ4 : 0#8 ∈ bs.drop (cIdx + 4) := mem_zero_drop_succ_fs hLt3 hZ3 (by change c3 ≠ 0#8; rw [hC3]; decide)
                      simp only [hC3, ↓reduceIte]
                      have hCset0 : (BitVec.truncate 32 (if (BitVec.truncate 32 (BitVec.zeroExtend 64 (0x28#8 : BitVec 8)) == BitVec.truncate 32 0x28#64) = true then
                          0#64 else 1#64) == 0#32) = true := by decide
                      sym_branch hIsOpen
                      · sym_bind_regs rbNL
                        have hNL := hNanLoop cIdx (bs.length - (cIdx + 4)) 0 rfl (by simpa using hZ4)
                          rbNL rfl rfl hx20A rfl
                          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                            x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                            d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                            d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq }
                        simp only [Nat.add_zero] at hNL
                        exact Reaches.mono_pre (by sep_frame) hNL
                      · exfalso
                        change bs[cIdx + 3]'hLt3 = 0x28#8 at hC3
                        rw [hC3] at hIsOpen
                        exact absurd hIsOpen (by decide)
                    · -- `nan` without `'('` -> unget `c3`, return `f128QNaN`
                      simp only [hC3, ↓reduceIte, Option.getD, Bool.false_eq_true]
                      sym_branch hIsOpen
                      · exfalso
                        have hC3Eq : bs[cIdx + 3]'hLt3 = 0x28#8 := by
                          revert hIsOpen; generalize bs[cIdx + 3]'hLt3 = x
                          revert x; apply byte_forall_fs; decide +kernel
                        exact hC3 hC3Eq
                      · sym_steps 1
                        sym_branch hShNeg
                        · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
                        · sym_steps 6
                          rw [rpos_sub_k_fs rpos (cIdx + 4) 1 (by omega), show cIdx + 4 - 1 = cIdx + 3 by omega]
                          sym_bind_regs rbR
                          exact Reaches.mono_pre (by sep_frame)
                            (hRet234 rbR f128QNaN _ rfl rfl
                              { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                                x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                                x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                                d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                                d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
      · -- `'i'`/`'I'` (`+011c`): parse `"nf"` + optional `"inity"`
        have hLoEqI : (c0 ||| 0x20#8) = 0x69#8 := by
          have h1 : BitVec.zeroExtend 32 (c0 ||| 0x20#8) = BitVec.zeroExtend 32 0x69#8 := by simpa using hNeI
          exact (byte_zext32_eq_iff_fs _ _).mp h1
        have hZ1' : 0#8 ∈ bs.drop (cIdx + 1) := hZ1 (by intro h0; rw [h0] at hLoEqI; exact absurd hLoEqI (by decide))
        have hLt1 : cIdx + 1 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 1) hZ1'
        let c1 := bs[cIdx + 1]'hLt1
        have hDrop1 : bs.drop (cIdx + 1) = c1 :: bs.drop (cIdx + 2) := List.drop_eq_getElem_cons hLt1
        simp only [hLoEqI, ↓reduceIte]
        sym_steps 3
        sym_branch hEqShend1
        · exfalso; exact hNoShend (cIdx + 1) hLt1 (by simpa using hEqShend1)
        · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 1) hLt1 hbd)
          sym_open_inv as ⟨Rbuf1, hRestore1⟩
          sym_steps 5
          sep_apply hRestore1
          rw [trunc32_zext64_or_imm20_fs]
          sym_branch hNeN1
          · have hC1NeN : (c1 ||| 0x20#8) ≠ 0x6e#8 := by intro h; rw [h] at hNeN1; exact absurd hNeN1 (by decide)
            have hResI1 :
                (match bs.drop (cIdx + 1) with
                 | c1 :: c2 :: rest3 =>
                   if (c1 ||| 0x20#8) = 0x6e#8 ∧ (c2 ||| 0x20#8) = 0x66#8 then
                     match rest3 with
                     | c3 :: rest4 =>
                       if (c3 ||| 0x20#8) = 0x69#8 then
                         match rest4 with
                         | c4 :: rest5 =>
                           if (c4 ||| 0x20#8) = 0x6e#8 then
                             match rest5 with
                             | c5 :: rest6 =>
                               if (c5 ||| 0x20#8) = 0x69#8 then
                                 match rest6 with
                                 | c6 :: rest7 =>
                                   if (c6 ||| 0x20#8) = 0x74#8 then
                                     match rest7 with
                                     | c7 :: _ =>
                                       if (c7 ||| 0x20#8) = 0x79#8 then { retVal := infVal, consumed := cIdx + 8, errnoOpt := none, didResetShlim := false }
                                       else if pok ≠ 0#32 then { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                                       else { retVal := 0#128, consumed := cIdx + 7, errnoOpt := some 22#32, didResetShlim := true }
                                     | [] => { retVal := 0#128, consumed := cIdx + 7, errnoOpt := some 22#32, didResetShlim := true }
                                   else if pok ≠ 0#32 then { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                                   else { retVal := 0#128, consumed := cIdx + 6, errnoOpt := some 22#32, didResetShlim := true }
                                 | [] => { retVal := 0#128, consumed := cIdx + 6, errnoOpt := some 22#32, didResetShlim := true }
                               else if pok ≠ 0#32 then { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                               else { retVal := 0#128, consumed := cIdx + 5, errnoOpt := some 22#32, didResetShlim := true }
                             | [] => { retVal := 0#128, consumed := cIdx + 5, errnoOpt := some 22#32, didResetShlim := true }
                           else if pok ≠ 0#32 then { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                           else { retVal := 0#128, consumed := cIdx + 4, errnoOpt := some 22#32, didResetShlim := true }
                         | [] => { retVal := 0#128, consumed := cIdx + 4, errnoOpt := some 22#32, didResetShlim := true }
                       else { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                     | [] => { retVal := infVal, consumed := cIdx + 3, errnoOpt := none, didResetShlim := false }
                   else if (c1 ||| 0x20#8) ≠ 0x6e#8 then { retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true }
                   else { retVal := 0#128, consumed := cIdx + 2, errnoOpt := some 22#32, didResetShlim := true }
                   | _ => ({ retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true } : FloatscanResult)) =
                  ({ retVal := 0#128, consumed := cIdx + 1, errnoOpt := some 22#32, didResetShlim := true } : FloatscanResult) := by
              rw [hDrop1]; cases bs.drop (cIdx + 2) with
              | nil => rfl
              | cons c2 r3 => simp [hC1NeN]
            rw [hResI1]; simp only [Option.getD, ↓reduceIte]
            sym_bind_regs rb34
            exact Reaches.mono_pre (by sep_frame)
              (hAtB34 rb34 (cIdx + 1 + 1) (by omega) rfl rfl
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                  d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
          · have hC1EqN : (c1 ||| 0x20#8) = 0x6e#8 := by
              have h1 : BitVec.zeroExtend 32 (c1 ||| 0x20#8) = BitVec.zeroExtend 32 0x6e#8 := by simpa using hNeN1
              exact (byte_zext32_eq_iff_fs _ _).mp h1
            have hZ2 : 0#8 ∈ bs.drop (cIdx + 2) :=
              mem_zero_drop_succ_fs hLt1 hZ1' (by intro h0; change bs[cIdx + 1]'hLt1 ||| 0x20#8 = 0x6e#8 at hC1EqN; rw [h0] at hC1EqN; exact absurd hC1EqN (by decide))
            have hLt2 : cIdx + 2 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 2) hZ2
            let c2 := bs[cIdx + 2]'hLt2
            have hDrop2 : bs.drop (cIdx + 2) = c2 :: bs.drop (cIdx + 3) := List.drop_eq_getElem_cons hLt2
            rw [hDrop1, hDrop2, show cIdx + 1 + 1 = cIdx + 2 by omega]
            sym_steps 3
            sym_branch hEqShend2
            · exfalso; exact hNoShend (cIdx + 2) hLt2 (by simpa using hEqShend2)
            · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 2) hLt2 hbd)
              sym_open_inv as ⟨Rbuf2, hRestore2⟩
              sym_steps 5
              sep_apply hRestore2
              rw [trunc32_zext64_or_imm20_fs]
              sym_branch hNeF
              · have hC2NeF : (c2 ||| 0x20#8) ≠ 0x66#8 := by intro h; rw [h] at hNeF; exact absurd hNeF (by decide)
                simp only [hC1EqN, hC2NeF, and_false, ↓reduceIte, ne_eq, not_true_eq_false, Option.getD]
                sym_bind_regs rb34
                exact Reaches.mono_pre (by sep_frame)
                  (hAtB34 rb34 (cIdx + 2 + 1) (by omega) rfl rfl
                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                      x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                      d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                      d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
              · have hC2EqF : (c2 ||| 0x20#8) = 0x66#8 := by
                  have h1 : BitVec.zeroExtend 32 (c2 ||| 0x20#8) = BitVec.zeroExtend 32 0x66#8 := by simpa using hNeF
                  exact (byte_zext32_eq_iff_fs _ _).mp h1
                have hZ3 : 0#8 ∈ bs.drop (cIdx + 3) :=
                  mem_zero_drop_succ_fs hLt2 hZ2 (by intro h0; change bs[cIdx + 2]'hLt2 ||| 0x20#8 = 0x66#8 at hC2EqF; rw [h0] at hC2EqF; exact absurd hC2EqF (by decide))
                have hLt3 : cIdx + 3 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 3) hZ3
                let c3 := bs[cIdx + 3]'hLt3
                have hDrop3 : bs.drop (cIdx + 3) = c3 :: bs.drop (cIdx + 4) := List.drop_eq_getElem_cons hLt3
                rw [hDrop3, show cIdx + 2 + 1 = cIdx + 3 by omega]
                simp only [hC1EqN, hC2EqF, and_self, ↓reduceIte]
                sym_steps 3
                sym_branch hEqShend3
                · exfalso; exact hNoShend (cIdx + 3) hLt3 (by simpa using hEqShend3)
                · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 3) hLt3 hbd)
                  sym_open_inv as ⟨Rbuf3, hRestore3⟩
                  sym_steps 5
                  sep_apply hRestore3
                  rw [trunc32_zext64_or_imm20_fs]
                  sym_branch hNeI3
                  · -- `"inf"` followed by non-`'i'` (`+0a0c`): unget 1, return `infVal`
                    have hC3NeI : (c3 ||| 0x20#8) ≠ 0x69#8 := by intro h; rw [h] at hNeI3; exact absurd hNeI3 (by decide)
                    simp only [hC3NeI, ↓reduceIte, Option.getD, Bool.false_eq_true]
                    sym_steps 1
                    sym_branch hShNeg
                    · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
                    · sym_steps 4
                      rw [rpos_sub_k_fs rpos (cIdx + 3 + 1) 1 (by omega), show cIdx + 3 + 1 - 1 = cIdx + 3 by omega]
                      sym_bind_regs rbR
                      exact Reaches.mono_pre (by sep_frame)
                        (hRet234 rbR infVal _ rfl hv0A
                          { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                            x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                            x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                            d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                            d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
                  · have hC3EqI : (c3 ||| 0x20#8) = 0x69#8 := by
                      have h1 : BitVec.zeroExtend 32 (c3 ||| 0x20#8) = BitVec.zeroExtend 32 0x69#8 := by simpa using hNeI3
                      exact (byte_zext32_eq_iff_fs _ _).mp h1
                    have hZ4 : 0#8 ∈ bs.drop (cIdx + 4) :=
                      mem_zero_drop_succ_fs hLt3 hZ3 (by intro h0; change bs[cIdx + 3]'hLt3 ||| 0x20#8 = 0x69#8 at hC3EqI; rw [h0] at hC3EqI; exact absurd hC3EqI (by decide))
                    have hLt4 : cIdx + 4 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 4) hZ4
                    let c4 := bs[cIdx + 4]'hLt4
                    have hDrop4 : bs.drop (cIdx + 4) = c4 :: bs.drop (cIdx + 5) := List.drop_eq_getElem_cons hLt4
                    rw [hDrop4, show cIdx + 3 + 1 = cIdx + 4 by omega]
                    simp only [hC3EqI, ↓reduceIte]
                    sym_steps 3
                    sym_branch hEqShend4
                    · exfalso; exact hNoShend (cIdx + 4) hLt4 (by simpa using hEqShend4)
                    · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 4) hLt4 hbd)
                      sym_open_inv as ⟨Rbuf4, hRestore4⟩
                      sym_steps 5
                      sep_apply hRestore4
                      rw [trunc32_zext64_or_imm20_fs]
                      sym_branch hNeN4
                      · have hC4NeN : (c4 ||| 0x20#8) ≠ 0x6e#8 := by intro h; rw [h] at hNeN4; exact absurd hNeN4 (by decide)
                        simp only [hC4NeN, ↓reduceIte]
                        sym_steps 1
                        sym_bind_regs rbB
                        exact Reaches.mono_pre (by sep_frame)
                          (hAtB28 rbB cIdx 4 infVal (Or.inl rfl) rfl rfl rfl hx20A hv0A
                            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                              x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                              d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                              d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
                      · have hC4EqN : (c4 ||| 0x20#8) = 0x6e#8 := by
                          have h1 : BitVec.zeroExtend 32 (c4 ||| 0x20#8) = BitVec.zeroExtend 32 0x6e#8 := by simpa using hNeN4
                          exact (byte_zext32_eq_iff_fs _ _).mp h1
                        have hZ5 : 0#8 ∈ bs.drop (cIdx + 5) :=
                          mem_zero_drop_succ_fs hLt4 hZ4 (by intro h0; change bs[cIdx + 4]'hLt4 ||| 0x20#8 = 0x6e#8 at hC4EqN; rw [h0] at hC4EqN; exact absurd hC4EqN (by decide))
                        have hLt5 : cIdx + 5 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 5) hZ5
                        let c5 := bs[cIdx + 5]'hLt5
                        have hDrop5 : bs.drop (cIdx + 5) = c5 :: bs.drop (cIdx + 6) := List.drop_eq_getElem_cons hLt5
                        rw [hDrop5, show cIdx + 4 + 1 = cIdx + 5 by omega]
                        simp only [hC4EqN, ↓reduceIte]
                        sym_steps 3
                        sym_branch hEqShend5
                        · exfalso; exact hNoShend (cIdx + 5) hLt5 (by simpa using hEqShend5)
                        · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 5) hLt5 hbd)
                          sym_open_inv as ⟨Rbuf5, hRestore5⟩
                          sym_steps 5
                          sep_apply hRestore5
                          rw [trunc32_zext64_or_imm20_fs]
                          sym_branch hNeI5
                          · have hC5NeI : (c5 ||| 0x20#8) ≠ 0x69#8 := by intro h; rw [h] at hNeI5; exact absurd hNeI5 (by decide)
                            simp only [hC5NeI, ↓reduceIte]
                            sym_steps 2
                            sym_bind_regs rbB
                            exact Reaches.mono_pre (by sep_frame)
                              (hAtB28 rbB cIdx 5 infVal (Or.inr (Or.inl rfl)) rfl rfl rfl hx20A hv0A
                                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                                  x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                                  d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                                  d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
                          · have hC5EqI : (c5 ||| 0x20#8) = 0x69#8 := by
                              have h1 : BitVec.zeroExtend 32 (c5 ||| 0x20#8) = BitVec.zeroExtend 32 0x69#8 := by simpa using hNeI5
                              exact (byte_zext32_eq_iff_fs _ _).mp h1
                            have hZ6 : 0#8 ∈ bs.drop (cIdx + 6) :=
                              mem_zero_drop_succ_fs hLt5 hZ5 (by intro h0; change bs[cIdx + 5]'hLt5 ||| 0x20#8 = 0x69#8 at hC5EqI; rw [h0] at hC5EqI; exact absurd hC5EqI (by decide))
                            have hLt6 : cIdx + 6 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 6) hZ6
                            let c6 := bs[cIdx + 6]'hLt6
                            have hDrop6 : bs.drop (cIdx + 6) = c6 :: bs.drop (cIdx + 7) := List.drop_eq_getElem_cons hLt6
                            rw [hDrop6, show cIdx + 5 + 1 = cIdx + 6 by omega]
                            simp only [hC5EqI, ↓reduceIte]
                            sym_steps 3
                            sym_branch hEqShend6
                            · exfalso; exact hNoShend (cIdx + 6) hLt6 (by simpa using hEqShend6)
                            · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 6) hLt6 hbd)
                              sym_open_inv as ⟨Rbuf6, hRestore6⟩
                              sym_steps 5
                              sep_apply hRestore6
                              rw [trunc32_zext64_or_imm20_fs]
                              sym_branch hNeT6
                              · have hC6NeT : (c6 ||| 0x20#8) ≠ 0x74#8 := by intro h; rw [h] at hNeT6; exact absurd hNeT6 (by decide)
                                simp only [hC6NeT, ↓reduceIte]
                                sym_steps 2
                                sym_bind_regs rbB
                                exact Reaches.mono_pre (by sep_frame)
                                  (hAtB28 rbB cIdx 6 infVal (Or.inr (Or.inr (Or.inl rfl))) rfl rfl rfl hx20A hv0A
                                    { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                                      x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                                      x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                                      d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                                      d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
                              · have hC6EqT : (c6 ||| 0x20#8) = 0x74#8 := by
                                  have h1 : BitVec.zeroExtend 32 (c6 ||| 0x20#8) = BitVec.zeroExtend 32 0x74#8 := by simpa using hNeT6
                                  exact (byte_zext32_eq_iff_fs _ _).mp h1
                                have hZ7 : 0#8 ∈ bs.drop (cIdx + 7) :=
                                  mem_zero_drop_succ_fs hLt6 hZ6 (by intro h0; change bs[cIdx + 6]'hLt6 ||| 0x20#8 = 0x74#8 at hC6EqT; rw [h0] at hC6EqT; exact absurd hC6EqT (by decide))
                                have hLt7 : cIdx + 7 < bs.length := mem_zero_drop_lt_fs bs (cIdx + 7) hZ7
                                let c7 := bs[cIdx + 7]'hLt7
                                have hDrop7 : bs.drop (cIdx + 7) = c7 :: bs.drop (cIdx + 8) := List.drop_eq_getElem_cons hLt7
                                rw [hDrop7, show cIdx + 6 + 1 = cIdx + 7 by omega]
                                simp only [hC6EqT, ↓reduceIte]
                                sym_steps 3
                                sym_branch hEqShend7
                                · exfalso; exact hNoShend (cIdx + 7) hLt7 (by simpa using hEqShend7)
                                · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (cIdx + 7) hLt7 hbd)
                                  sym_open_inv as ⟨Rbuf7, hRestore7⟩
                                  sym_steps 5
                                  sep_apply hRestore7
                                  rw [trunc32_zext64_or_imm20_fs]
                                  sym_branch hNeY7
                                  · have hC7NeY : (c7 ||| 0x20#8) ≠ 0x79#8 := by intro h; rw [h] at hNeY7; exact absurd hNeY7 (by decide)
                                    simp only [hC7NeY, ↓reduceIte]
                                    sym_steps 2
                                    sym_bind_regs rbB
                                    exact Reaches.mono_pre (by sep_frame)
                                      (hAtB28 rbB cIdx 7 infVal (Or.inr (Or.inr (Or.inr rfl))) rfl rfl rfl hx20A hv0A
                                        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                                          x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                                          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                                          d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                                          d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
                                  · -- `"infinity"` complete -> fall into `+0234`!
                                    have hC7EqY : (c7 ||| 0x20#8) = 0x79#8 := by
                                      have h1 : BitVec.zeroExtend 32 (c7 ||| 0x20#8) = BitVec.zeroExtend 32 0x79#8 := by simpa using hNeY7
                                      exact (byte_zext32_eq_iff_fs _ _).mp h1
                                    simp only [hC7EqY, ↓reduceIte, Option.getD, Bool.false_eq_true]
                                    rw [show cIdx + 7 + 1 = cIdx + 8 by omega]
                                    sym_bind_regs rbR
                                    exact Reaches.mono_pre (by sep_frame)
                                      (hRet234 rbR infVal _ rfl hv0A
                                        { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                                          x23_eq := hcsA.x23_eq, x24_eq := hcsA.x24_eq, x25_eq := hcsA.x25_eq, x26_eq := hcsA.x26_eq,
                                          x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                                          d8_eq := hcsA.d8_eq, d9_eq := hcsA.d9_eq, d10_eq := hcsA.d10_eq, d11_eq := hcsA.d11_eq,
                                          d12_eq := hcsA.d12_eq, d13_eq := hcsA.d13_eq, d14_eq := hcsA.d14_eq, d15_eq := hcsA.d15_eq })
    -- =========================================================================
    -- Sign Handling at `+0090` (after whitespace skip finds first non-space `b0`)
    -- =========================================================================
    have hSign90 : ∀ (rbS : MachineRegs) (spIdx : Nat) (b0 : BitVec 8) (hLt0 : spIdx < bs.length),
        bs[spIdx]'hLt0 = b0 →
        0#8 ∈ bs.drop spIdx →
        isAsciiSpaceByte b0 = false →
        countSpaces bs = spIdx →
        rbS.sp = rb0.sp - 0xb0#64 →
        BitVec.truncate 32 rbS.x1 = BitVec.zeroExtend 32 b0 →
        rbS.x19 = f →
        BitVec.truncate 32 rbS.x20 = pok →
        BitVec.truncate 32 rbS.x21 = bits →
        BitVec.truncate 32 rbS.x22 = emin →
        CalleeSavedPreserved rb0 { rbS with
          x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
          x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
        let res := floatscanPure ops bs prec pok
        Reaches onExit (pl.atomAddr floatscanAtom.id + 0x90#64)
          (floatscanHexParseCodeCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
            ptsTo (pl.atomAddr cst16_off60Atom.id) .discarded (leBytes128 f128PosInf) ∗
            ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (leBytes128 f128NegInf) ∗
            ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN) ∗
            C.hex.ctx ∗ C.ctxDec ∗ ctxSh ∗ regsOwn rbS ∗
            StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
            ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
            ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
            ptsToUninit (rb0.sp - 0x80#64) 32 ∗
            ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
            ptsToUninit (rb0.sp - 0x50#64) 80 ∗
            ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (spIdx + 1))) ∗
            ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
            ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
            ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
            ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
          fun pc' =>
            ⌜pc' = rb0.x30⌝ ∗
            sepExists fun rb' =>
              ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
              regsOwn rb' ∗ StackBelow rb0.sp cap ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
              (if res.didResetShlim then QSh
               else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                 ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                 ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro rbS spIdx b0 hLt0 hb0 hZ0 _ hCnt hspS hx1S hx19S hx20S hx21S hx22S hcsS
      have hDropSp : bs.drop spIdx = b0 :: bs.drop (spIdx + 1) := by
        rw [← hb0]; exact List.drop_eq_getElem_cons hLt0
      unfold floatscanPure
      simp only [hNotGt2, ↓reduceIte, hCnt, hDropSp]
      have hrbS : rbS = { rbS with x19 := f, sp := rb0.sp - 0xb0#64 } := by
        cases rbS; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx19S, hspS⟩
      sep_apply (Entails.of_eq (congrArg regsOwn hrbS))
      sym_steps 2
      rw [hx1S]
      sym_branch hNotSign
      · -- Neither `'+'` nor `'-'` (`+0100..+010c`) -> `+0110` with `sign = 1, infVal = +∞, c0 = b0, cIdx = spIdx`
        have hNot2d : b0 ≠ 0x2d#8 := by
          intro h; rw [h] at hNotSign; exact absurd hNotSign (by decide)
        have hNot2b : b0 ≠ 0x2b#8 := by
          intro h; rw [h] at hNotSign; exact absurd hNotSign (by decide)
        simp only [hNot2d, hNot2b, ↓reduceIte]
        sym_steps 3
        sym_bind_regs rbA
        have hZ1 : b0 ≠ 0#8 → 0#8 ∈ bs.drop (spIdx + 1) := fun hne =>
          mem_zero_drop_succ_fs hLt0 hZ0 (by rw [hb0]; exact hne)
        exact Reaches.mono_pre (by sep_frame)
          (hAfterSign rbA spIdx b0 1#32 f128PosInf (by omega) hZ1 rfl hx1S rfl hx20S hx21S hx22S rfl rfl
            { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
              x23_eq := hcsS.x23_eq, x24_eq := hcsS.x24_eq, x25_eq := hcsS.x25_eq, x26_eq := hcsS.x26_eq,
              x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              d8_eq := hcsS.d8_eq, d9_eq := hcsS.d9_eq, d10_eq := hcsS.d10_eq, d11_eq := hcsS.d11_eq,
              d12_eq := hcsS.d12_eq, d13_eq := hcsS.d13_eq, d14_eq := hcsS.d14_eq, d15_eq := hcsS.d15_eq })
      · -- Sign `'+'` or `'-'` (`+009c`): set `sign` & `infVal`, then read `c0 = bs[spIdx + 1]` at `+00b4`
        have hIsSign : b0 = 0x2b#8 ∨ b0 = 0x2d#8 := by
          have h := sign_tst_eq_fs b0
          simp only [show BitVec.truncate 32 43#64 = 0x2b#32 from rfl, bne_eq_false_iff_eq] at hNotSign
          rw [hNotSign, beq_self_eq_true] at h
          simpa using h.symm
        have hZ1 : 0#8 ∈ bs.drop (spIdx + 1) :=
          mem_zero_drop_succ_fs hLt0 hZ0 (by rcases hIsSign with rfl | rfl <;> (rw [hb0]; decide))
        have hLt1 : spIdx + 1 < bs.length := mem_zero_drop_lt_fs bs (spIdx + 1) hZ1
        let c0 := bs[spIdx + 1]'hLt1
        have hDrop1 : bs.drop (spIdx + 1) = c0 :: bs.drop (spIdx + 2) := List.drop_eq_getElem_cons hLt1
        have hZ2 : c0 ≠ 0#8 → 0#8 ∈ bs.drop (spIdx + 1 + 1) := fun hne => mem_zero_drop_succ_fs hLt1 hZ1 hne
        sym_steps 1
        sym_branch hEqMinus
        · -- `b0 = '-'` (`+00d4..+00e4` -> `+00b4..+00d0` -> `+0110`)
          have hB2d : b0 = 0x2d#8 := by
            have h1 : BitVec.zeroExtend 32 b0 = BitVec.zeroExtend 32 0x2d#8 := by rw [← hx1S]; simpa using hEqMinus
            exact (byte_zext32_eq_iff_fs _ _).mp h1
          simp only [hB2d, ↓reduceIte, hDrop1]
          sym_steps 7
          sym_branch hEqShend
          · exfalso; exact hNoShend (spIdx + 1) hLt1 (by simpa using hEqShend)
          · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (spIdx + 1) hLt1 hbd)
            sym_open_inv as ⟨Rbuf, hRestore⟩
            sym_steps 4
            sep_apply hRestore
            sym_bind_regs rbA
            exact Reaches.mono_pre (by sep_frame)
              (hAfterSign rbA (spIdx + 1) c0 (BitVec.ofInt 32 (-1)) f128NegInf (by omega) hZ2
                rfl (trunc32_zext64_byte_fs c0) rfl hx20S hx21S hx22S rfl rfl
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsS.x23_eq, x24_eq := hcsS.x24_eq, x25_eq := hcsS.x25_eq, x26_eq := hcsS.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsS.d8_eq, d9_eq := hcsS.d9_eq, d10_eq := hcsS.d10_eq, d11_eq := hcsS.d11_eq,
                  d12_eq := hcsS.d12_eq, d13_eq := hcsS.d13_eq, d14_eq := hcsS.d14_eq, d15_eq := hcsS.d15_eq })
        · -- `b0 = '+'` (`+00a4..+00d0` -> `+0110`)
          have hB2b : b0 = 0x2b#8 := by
            rcases hIsSign with h | h
            · exact h
            · exfalso; rw [hx1S, h] at hEqMinus; exact absurd hEqMinus (by decide)
          simp only [hB2b, show (0x2b#8 : BitVec 8) ≠ 0x2d#8 by decide, ↓reduceIte, hDrop1]
          sym_steps 6
          sym_branch hEqShend
          · exfalso; exact hNoShend (spIdx + 1) hLt1 (by simpa using hEqShend)
          · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs (spIdx + 1) hLt1 hbd)
            sym_open_inv as ⟨Rbuf, hRestore⟩
            sym_steps 4
            sep_apply hRestore
            sym_bind_regs rbA
            exact Reaches.mono_pre (by sep_frame)
              (hAfterSign rbA (spIdx + 1) c0 1#32 f128PosInf (by omega) hZ2
                rfl (trunc32_zext64_byte_fs c0) rfl hx20S hx21S hx22S rfl rfl
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsS.x23_eq, x24_eq := hcsS.x24_eq, x25_eq := hcsS.x25_eq, x26_eq := hcsS.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsS.d8_eq, d9_eq := hcsS.d9_eq, d10_eq := hcsS.d10_eq, d11_eq := hcsS.d11_eq,
                  d12_eq := hcsS.d12_eq, d13_eq := hcsS.d13_eq, d14_eq := hcsS.d14_eq, d15_eq := hcsS.d15_eq })
    -- =========================================================================
    -- Whitespace Skip Loop at `+0068..+008c`
    -- =========================================================================
    have hWsLoop : ∀ (rem idx : Nat),
        bs.length - idx = rem →
        0#8 ∈ bs.drop idx →
        countSpaces bs = idx + countSpaces (bs.drop idx) →
        ∀ (rbW : MachineRegs),
          rbW.sp = rb0.sp - 0xb0#64 →
          rbW.x2 = shend →
          rbW.x19 = f →
          BitVec.truncate 32 rbW.x20 = pok →
          BitVec.truncate 32 rbW.x21 = bits →
          BitVec.truncate 32 rbW.x22 = emin →
          CalleeSavedPreserved rb0 { rbW with
            x19 := rb0.x19, x20 := rb0.x20, x21 := rb0.x21, x22 := rb0.x22,
            x27 := rb0.x27, x28 := rb0.x28, x29 := rb0.x29, sp := rb0.sp } →
          let res := floatscanPure ops bs prec pok
          Reaches onExit (pl.atomAddr floatscanAtom.id + 0x68#64)
            (floatscanHexParseCodeCtx pl ∗ CodeAtomLoaded floatscanAtom pl ∗
              ptsTo (pl.atomAddr cst16_off60Atom.id) .discarded (leBytes128 f128PosInf) ∗
              ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded (leBytes128 f128NegInf) ∗
              ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded (leBytes128 f128QNaN) ∗
              C.hex.ctx ∗ C.ctxDec ∗ ctxSh ∗ regsOwn rbW ∗
              StackBelow (rb0.sp - 0xb0#64) (cap - 0xb0) ∗
              ptsTo (rb0.sp - 0xb0#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsTo (rb0.sp - 0xa0#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
              ptsTo (rb0.sp - 0x90#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
              ptsToUninit (rb0.sp - 0x80#64) 32 ∗
              ptsTo (rb0.sp - 0x60#64) .full (leBytes64 rb0.x27 ++ leBytes64 rb0.x28) ∗
              ptsToUninit (rb0.sp - 0x50#64) 80 ∗
              ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
              ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
              ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
              ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh ∗ P)
            fun pc' =>
              ⌜pc' = rb0.x30⌝ ∗
              sepExists fun rb' =>
                ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
                regsOwn rb' ∗ StackBelow rb0.sp cap ∗
                ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
                ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
                (if res.didResetShlim then QSh
                 else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 res.consumed)) ∗
                   ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
                   ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh) ∗ P := by
      intro rem
      induction rem with
      | zero =>
        intro idx hRem hZ
        exfalso; have := mem_zero_drop_lt_fs bs idx hZ; omega
      | succ rem ih =>
        intro idx hRem hZ hCnt rbW hspW hx2W hx19W hx20W hx21W hx22W hcsW
        have hLt : idx < bs.length := mem_zero_drop_lt_fs bs idx hZ
        let b := bs[idx]'hLt
        have hrbW : rbW = { rbW with x2 := shend, x19 := f, sp := rb0.sp - 0xb0#64 } := by
          cases rbW; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx2W, hx19W, hspW⟩
        sep_apply (Entails.of_eq (congrArg regsOwn hrbW))
        sym_steps 3
        sym_branch hEqShend
        · exfalso; exact hNoShend idx hLt (by simpa using hEqShend)
        · sep_apply (ptsTo_focus_byte_fs rpos dqBuf bs idx hLt hbd)
          sym_open_inv as ⟨Rbuf, hRestore⟩
          sym_steps 4
          sep_apply hRestore
          sym_steps! 1
          rw [show BitVec.truncate 32 0x20#64 = 0x20#32 from rfl,
            show BitVec.truncate 32 0x09#64 = 0x09#32 from rfl,
            show BitVec.truncate 32 0x04#64 = 0x04#32 from rfl]
          sym_branch hLs
          · have hSp : isAsciiSpaceByte b = true := by rw [← isSpace_ccmp_cond_fs]; exact hLs
            have hBNe0 : b ≠ 0#8 := by intro h0; rw [h0] at hSp; exact absurd hSp (by decide)
            have hZ' : 0#8 ∈ bs.drop (idx + 1) := mem_zero_drop_succ_fs hLt hZ hBNe0
            have hCnt' : countSpaces bs = (idx + 1) + countSpaces (bs.drop (idx + 1)) := by
              rw [hCnt, List.drop_eq_getElem_cons hLt]; dsimp only [b] at hSp; simp [countSpaces, hSp]; omega
            sym_bind_regs rbW'
            exact Reaches.mono_pre (by sep_perm)
              (ih (idx + 1) (by omega) hZ' hCnt' rbW' rfl rfl rfl hx20W hx21W hx22W
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsW.x23_eq, x24_eq := hcsW.x24_eq, x25_eq := hcsW.x25_eq, x26_eq := hcsW.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsW.d8_eq, d9_eq := hcsW.d9_eq, d10_eq := hcsW.d10_eq, d11_eq := hcsW.d11_eq,
                  d12_eq := hcsW.d12_eq, d13_eq := hcsW.d13_eq, d14_eq := hcsW.d14_eq, d15_eq := hcsW.d15_eq })
          · have hSp : isAsciiSpaceByte b = false := by rw [← isSpace_ccmp_cond_fs]; exact hLs
            have hCntEq : countSpaces bs = idx := by
              rw [hCnt, List.drop_eq_getElem_cons hLt]; dsimp only [b] at hSp; simp [countSpaces, hSp]
            sym_bind_regs rbS
            exact Reaches.mono_pre (by sep_perm)
              (hSign90 rbS idx b hLt rfl hZ hSp hCntEq rfl (trunc32_zext64_byte_fs b) rfl hx20W hx21W hx22W
                { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
                  x23_eq := hcsW.x23_eq, x24_eq := hcsW.x24_eq, x25_eq := hcsW.x25_eq, x26_eq := hcsW.x26_eq,
                  x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                  d8_eq := hcsW.d8_eq, d9_eq := hcsW.d9_eq, d10_eq := hcsW.d10_eq, d11_eq := hcsW.d11_eq,
                  d12_eq := hcsW.d12_eq, d13_eq := hcsW.d13_eq, d14_eq := hcsW.d14_eq, d15_eq := hcsW.d15_eq })
    -- Invoke `hWsLoop` from `idx = 0`!
    sym_bind_regs rbW0
    have hWs0 := hWsLoop bs.length 0 (by omega) (by simpa using hZero0) (by simp)
      rbW0 rfl rfl rfl
      (by dsimp only [rbW0]; simp [BitVec.truncate, BitVec.zeroExtend, ← hx2])
      (by dsimp only [rbW0]; simp [BitVec.truncate, BitVec.zeroExtend])
      (by dsimp only [rbW0]; simp [BitVec.truncate, BitVec.zeroExtend])
      { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl,
        x23_eq := rfl, x24_eq := rfl, x25_eq := rfl, x26_eq := rfl,
        x27_eq := rfl, x28_eq := rfl, x29_eq := rfl, sp_eq := rfl,
        d8_eq := rfl, d9_eq := rfl, d10_eq := rfl, d11_eq := rfl,
        d12_eq := rfl, d13_eq := rfl, d14_eq := rfl, d15_eq := rfl }
    rw [show rpos + BitVec.ofNat 64 0 = rpos by bv_omega] at hWs0
    refine Reaches.mono_pre (by simp only [P]; sep_perm) (Reaches.mono_post (fun _ => ?_) hWs0)
    refine sepConj_mono (Entails.refl _) (sepExists_mono fun _ => ?_)
    simp only [P]
    refine pure_sepConj_elim_left fun ⟨h1, h2⟩ =>
      Entails.trans (pure_sepConj_intro_left h1 (pure_sepConj_intro_left h2 (Entails.refl _))) (by sep_perm)

/-! ## 4. Existential Interface Bundle -/

public section

/-- Existential interface bundle for musl's `__floatscan`. -/
structure FloatscanIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ops : F128Ops) (addStk subStk mulStk decStk : Nat) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  floatscan_ok : ∀ {shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
      f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs oldErrno PSh QSh,
    (∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh }) →
    AbiCallOk onExit (pl.symAddr "__floatscan") (Ctx ∗ ctxSh)
      (floatscanSpec ops f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs
        oldErrno addStk subStk mulStk shStk decStk PSh QSh)

attribute [instance] FloatscanIface.isPers

/-- Build `FloatscanIface` from `FloatscanPlacement` and `FloatscanCallees`. -/
def mkFloatscanIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk decStk : Nat}
    (hPl : FloatscanPlacement pl)
    (C : FloatscanCallees onExit pl ops addStk subStk mulStk decStk) :
    FloatscanIface onExit pl ops addStk subStk mulStk decStk where
  Ctx := floatscanCodeCtx pl ∗ C.hex.ctx ∗ C.ctxDec
  floatscan_ok := fun f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs oldErrno PSh QSh hShlim =>
    AbiCallOk.mono_ctx (by sep_perm)
      (floatscan_sym_ok onExit pl hPl C f rpos shend shlim tp prec pok dqBuf dqShend dqShlim bs oldErrno PSh QSh hShlim)

end

end VerifiedLibraries.MuslRust
