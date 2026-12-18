/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.HaclSha256UpdateNblocksDecomp
meta import ProofLib.SymExec.Stepper
meta import GeneratedLean.CryptoAtoms

/-!
# Base Subroutines & Helpers for `libcrux_sha2::hacl` (`Crypto.Sha2.HaclApiBase`)

Defines `HaclSha256Placement`, `HaclSha256LoadedCtx`, `.rodata` & SIMD `rev32` helpers, and verifies
`sha256_init`, `sha256_finish`, and `sha256_update_nblocks` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac MachineRegs AbiSpec AbiCallOk Reaches
  StackBelow regsOwn emp ptsTo ptsToUninit Entails ptsTo_append
  sepConj_assoc sepConj_mono_right sepExists_elim sepExists_intro sepExists_sepConj_left
  pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (
  LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  dataAtomRealizesBytes dataAtomRealizesSlice
)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64)
open LibsignalBinary.Generated.Crypto (
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom
  libcrux_sha2_cst16_offe0Atom
  libcrux_sha2_cst16_offf0Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes ptsTo_shaStateBytes_eq_cells32 leBytes32_rev32_eq_toBEBytes_4
  chunks64_of_length_lt chunks64_exact_one chunks64_take_succ_blocks
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclUpdate (
  haclSha256UpdateSym haclSha256UpdateSpec haclSha256UpdateSpec_frameX16
  haclSha256UpdateSpec_frameX30 hacl_sha256_update_atom_ok
)

attribute [local simp] haclSha256UpdateSpec_frameX16 haclSha256UpdateSpec_frameX30

/-! ## 1. Symbols, Placement Conditions, & Persistent Loaded Context -/

@[expose] def haclSha256InitSym : String := "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_init"
@[expose] def haclSha256UpdateNblocksSym : String := "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocks"
@[expose] def haclSha256UpdateLastSym : String := "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_last"
@[expose] def haclSha256FinishSym : String := "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finish"
@[expose] def haclHash256Sym : String := "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256"

/-- Static symbol-to-atom and veneer-absence placement facts for `libcrux_sha2::hacl` SHA-256. -/
structure HaclSha256Placement (pl : LinkPlacement) : Prop where
  sym_sha256_init : pl.symAddr haclSha256InitSym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom.id := by decide
  sym_sha256_update : pl.symAddr haclSha256UpdateSym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.id := by decide
  sym_sha256_update_nblocks : pl.symAddr haclSha256UpdateNblocksSym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom.id := by decide
  sym_sha256_update_last : pl.symAddr haclSha256UpdateLastSym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id := by decide
  sym_sha256_finish : pl.symAddr haclSha256FinishSym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom.id := by decide
  sym_hash_256 : pl.symAddr haclHash256Sym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id := by decide
  ven_nblocks_update : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom.id 0x48 = none := by decide
  ven_last_memcpy : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0x60 = none := by decide
  ven_last_update1 : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0xa4 = none := by decide
  ven_last_update2 : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom.id 0xc4 = none := by decide
  ven_hash256_update : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id 0x74 = none := by decide
  ven_hash256_last : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom.id 0xac = none := by decide

/-- Persistent loaded code and `.rodata.cst16` IV atoms for `libcrux_sha2::hacl` SHA-256. -/
@[expose] def HaclSha256LoadedCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_lastAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl ∗
  CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256Atom pl ∗
  RODataAtomLoaded libcrux_sha2_cst16_offe0Atom pl ∗
  RODataAtomLoaded libcrux_sha2_cst16_offf0Atom pl

instance (pl : LinkPlacement) : SepPersistent (HaclSha256LoadedCtx pl) := by
  unfold HaclSha256LoadedCtx; infer_instance

private theorem dataAtomRealizesBytes_congr {a1 a2 : ObjDataAtom} (pl : LinkPlacement)
    (base : BitVec 64) (hsz : a2.size = a1.size) (hrel : a2.relocs = a1.relocs) :
    ∀ fuel off ar sr,
      dataAtomRealizesBytes a2 pl base fuel off ar sr =
        dataAtomRealizesBytes a1 pl base fuel off ar sr
  | 0, _, _, _ => by simp [dataAtomRealizesBytes, hsz]
  | fuel + 1, _, ar, sr => by
    simp only [dataAtomRealizesBytes, hsz, hrel]
    split
    · rfl
    · split <;> (try split) <;> simp [dataAtomRealizesBytes_congr pl base hsz hrel fuel]

/-- Transfer `RODataAtomLoaded` across identical relocation-free `.rodata` atoms co-located by `SHF_MERGE`. -/
theorem roDataAtomLoaded_of_eq_addr {primary secondary : ObjDataAtom} {pl : LinkPlacement}
    (haddr : pl.atomAddr secondary.id = pl.atomAddr primary.id)
    (halign : secondary.align = primary.align := by decide)
    (hsz : secondary.size = primary.size := by decide)
    (hbs : secondary.bytes = primary.bytes := by decide)
    (hr1 : primary.relocs = [] := by rfl) (hr2 : secondary.relocs = [] := by rfl) :
    RODataAtomLoaded primary pl ⊢ RODataAtomLoaded secondary pl := by
  unfold RODataAtomLoaded
  refine sepExists_elim fun slice => pure_sepConj_elim_left fun hreal => ?_
  have hreal2 : dataAtomRealizesSlice secondary pl slice = true := by
    unfold dataAtomRealizesSlice at hreal ⊢
    rw [haddr, halign, hsz, hbs]; dsimp only at hreal ⊢
    rwa [dataAtomRealizesBytes_congr pl (pl.atomAddr primary.id) hsz (hr2.trans hr1.symm)]
  rw [← haddr]
  refine Entails.trans (pure_sepConj_intro_left hreal2 Entails.rfl)
    (sepExists_intro (fun s => ⌜dataAtomRealizesSlice secondary pl s = true⌝ ∗
      ptsTo (pl.atomAddr secondary.id) .discarded s) slice)

/-! ## 2. Shared Byte, Arithmetic, & SIMD `rev32` Helpers -/

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (by sep_perm) (Reaches.pure_left hk)

private theorem not_beq64_of_ge {x y : BitVec 64} {n : Nat}
    (hx : n ≤ x.toNat) (hy : y.toNat < n := by decide) (heq : (x == y) = true) : False := by
  rw [beq_iff_eq] at heq; subst heq; omega

private theorem not_bls64_of_ge {x y : BitVec 64} {n : Nat}
    (hx : n ≤ x.toNat) (hy : y.toNat < n := by decide) (hls : decide (x ≤ y) = true) : False := by
  rw [decide_eq_true_eq, BitVec.le_def] at hls; omega

private theorem ptsTo_take_drop (p : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {k : Nat} (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take k) ∗ ptsTo (p + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take_of_le hk]

/-- Pure 32-bit lane byte-reversal matching the AArch64 SIMD `rev32 v.16b, v.16b` evaluator. -/
@[expose] def simdRev32Word (w : BitVec 32) : BitVec 32 :=
  0#32 ||| (((w >>> 0) &&& 0xff#32) <<< 24) |||
    (((w >>> 8) &&& 0xff#32) <<< 16) |||
    (((w >>> 16) &&& 0xff#32) <<< 8) |||
    (((w >>> 24) &&& 0xff#32) <<< 0)

/-- Pure 128-bit `rev32 v.16b, v.16b` result. -/
@[expose] def simdRev32_128 (v : BitVec 128) : BitVec 128 :=
  simdRev32Word (v.extractLsb' 96 32) ++ simdRev32Word (v.extractLsb' 64 32) ++
    simdRev32Word (v.extractLsb' 32 32) ++ simdRev32Word (v.extractLsb' 0 32)

private theorem simdRev32Word_eq_rev32 (w : BitVec 32) :
    simdRev32Word w = (rev32_64 (w.zeroExtend 64)).truncate 32 := by
  unfold simdRev32Word rev32_64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero,
    Bool.false_or, hi, decide_true, Bool.true_and, Nat.zero_add]
  interval_cases i <;> simp

private theorem leBytes32_simdRev32Word (w : BitVec 32) :
    leBytes32 (simdRev32Word w) = toBEBytes 4 w := by
  rw [simdRev32Word_eq_rev32, leBytes32_rev32_eq_toBEBytes_4]

private theorem extractLsb'_append_hi {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2)
    (s len : Nat) (hs : w2 ≤ s) :
    (hi ++ lo).extractLsb' s len = hi.extractLsb' (s - w2) len := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.getLsbD_append, hk, show ¬(s + k < w2) by omega, show s + k - w2 = s - w2 + k by omega]

private theorem extractLsb'_append_lo {w1 w2 : Nat} (hi : BitVec w1) (lo : BitVec w2)
    (s len : Nat) (hs : s + len ≤ w2) :
    (hi ++ lo).extractLsb' s len = lo.extractLsb' s len := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [BitVec.getLsbD_append, hk, show s + k < w2 by omega]

private theorem leBytes128_pack4_32 (a b c d : BitVec 32) :
    leBytes128 (d ++ c ++ b ++ a) =
      leBytes32 a ++ leBytes32 b ++ leBytes32 c ++ leBytes32 d := by
  have h1 : d ++ c ++ b ++ a = (d ++ c) ++ (b ++ a) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append]
    by_cases h32 : i < 32
    · have h64 : i < 64 := by omega
      simp only [h32, h64, ↓reduceIte]
    · by_cases h64 : i < 64
      · have h32' : i - 32 < 32 := by omega
        simp only [h32, h64, h32', ↓reduceIte]
      · by_cases h96 : i < 96
        · have h32' : ¬(i - 32 < 32) := by omega
          have h32'' : i - 32 - 32 < 32 := by omega
          have h64' : i - 64 < 32 := by omega
          simp only [h32, h64, h32', h32'', h64', ↓reduceIte]
          exact congrArg c.getLsbD (by omega)
        · have h32' : ¬(i - 32 < 32) := by omega
          have h32'' : ¬(i - 32 - 32 < 32) := by omega
          have h64' : ¬(i - 64 < 32) := by omega
          simp only [h32, h64, h32', h32'', h64', ↓reduceIte]
          exact congrArg d.getLsbD (by omega)
  have hp (x y : BitVec 32) : leBytes64 (x ++ y) = leBytes32 y ++ leBytes32 x := by
    unfold leBytes64 leBytes32
    simp (discharger := decide) only [extractLsb'_append_lo, extractLsb'_append_hi, Nat.reduceSub]; rfl
  rw [h1, AtomSep.Pure.leBytes128_append, hp b a, hp d c]; simp only [List.append_assoc]

private theorem rev32_quad_eq (w0 w1 w2 w3 : BitVec 32) :
    leBytes128 (simdRev32_128 (word128OfBytesLE
        (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3) 0)) =
      toBEBytes 4 w0 ++ toBEBytes 4 w1 ++ toBEBytes 4 w2 ++ toBEBytes 4 w3 := by
  have hv : word128OfBytesLE (leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3) 0 =
      w3 ++ w2 ++ w1 ++ w0 := by
    rw [← leBytes128_pack4_32]; exact AtomSep.Pure.word128OfBytesLE_leBytes128 _
  have hself (w : BitVec 32) : w.extractLsb' 0 32 = w := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  rw [hv]; unfold simdRev32_128
  simp (discharger := decide) only [extractLsb'_append_lo, extractLsb'_append_hi, Nat.reduceSub,
    hself, leBytes128_pack4_32, leBytes32_simdRev32Word]

private theorem drop_step16 {bs : List (BitVec 8)} {off : Nat} (h : off + 16 ≤ bs.length) :
    bs.drop off = leBytes128 (word128OfBytesLE bs off) ++ bs.drop (off + 16) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE h, ← List.drop_drop, List.take_append_drop]

theorem bytes32_chunks2 (bs : List (BitVec 8)) (h : bs.length = 32) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) := by
  conv_lhs => rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 32)]

theorem bytes64_chunks4 (bs : List (BitVec 8)) (h : bs.length = 64) :
    bs = leBytes128 (word128OfBytesLE bs 0) ++ leBytes128 (word128OfBytesLE bs 16) ++
      leBytes128 (word128OfBytesLE bs 32) ++ leBytes128 (word128OfBytesLE bs 48) := by
  conv_lhs =>
    rw [show bs = bs.drop 0 from rfl, drop_step16 (by omega), drop_step16 (by omega),
        drop_step16 (by omega), drop_step16 (by omega)]
  simp [List.drop_eq_nil_of_le (by omega : bs.length ≤ 64), List.append_assoc]

theorem shaStateBytes_rev32_pair_eq (st : ShaState) :
    leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes st) 0)) ++
      leBytes128 (simdRev32_128 (word128OfBytesLE (shaStateBytes st) 16)) =
      st.toList.flatMap (toBEBytes 4) := by
  rcases st with ⟨l, hl⟩
  rcases l with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hl)
  set lo := leBytes32 w0 ++ leBytes32 w1 ++ leBytes32 w2 ++ leBytes32 w3
  set hi := leBytes32 w4 ++ leBytes32 w5 ++ leBytes32 w6 ++ leBytes32 w7
  have hlo : lo.length = 16 := by simp [lo, AtomSep.Pure.leBytes32_length]
  have hhi : hi.length = 16 := by simp [hi, AtomSep.Pure.leBytes32_length]
  have hxs : shaStateBytes ⟨[w0, w1, w2, w3, w4, w5, w6, w7], rfl⟩ = lo ++ hi := by
    simp [shaStateBytes, lo, hi, List.append_assoc]
  rw [hxs]
  have hw0 : word128OfBytesLE (lo ++ hi) 0 = word128OfBytesLE lo 0 := by
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128, List.drop_zero,
      List.take_append_of_le_length (le_of_eq hlo.symm), List.take_of_length_le (le_of_eq hlo)] using
      congrArg (fun bs => word128OfBytesLE bs 0)
        (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := lo ++ hi) (off := 0) (by rw [List.length_append, hlo, hhi]; decide))
  have hw16 : word128OfBytesLE (lo ++ hi) 16 = word128OfBytesLE hi 0 := by
    simpa [AtomSep.Pure.word128OfBytesLE_leBytes128,
      List.drop_append_of_le_length (le_of_eq hlo.symm),
      List.drop_eq_nil_of_le (le_of_eq hlo), List.nil_append, List.take_of_length_le (le_of_eq hhi)] using
      congrArg (fun bs => word128OfBytesLE bs 0)
        (AtomSep.Pure.leBytes128_word128OfBytesLE (xs := lo ++ hi) (off := 16) (by rw [List.length_append, hlo, hhi]))
  rw [hw0, hw16, rev32_quad_eq, rev32_quad_eq]; simp [List.append_assoc]

theorem leBytes64_rev64_eq_toBEBytes_8 (w : BitVec 64) :
    leBytes64 (rev64 w) = toBEBytes 8 w := by
  unfold leBytes64 toBEBytes rev64
  have hs (k : Nat) (hk : k < 8) :
      (w.extractLsb' 0 8 ++ w.extractLsb' 8 8 ++ w.extractLsb' 16 8 ++ w.extractLsb' 24 8 ++
       w.extractLsb' 32 8 ++ w.extractLsb' 40 8 ++ w.extractLsb' 48 8 ++ w.extractLsb' 56 8).extractLsb'
         (8 * k) 8 = w.extractLsb' (56 - 8 * k) 8 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    interval_cases k <;> interval_cases i <;> rfl
  dsimp only [List.map, List.range, List.range.loop]
  simp only [hs 0 (by decide), hs 1 (by decide), hs 2 (by decide), hs 3 (by decide),
    hs 4 (by decide), hs 5 (by decide), hs 6 (by decide), hs 7 (by decide)]; rfl

theorem setWidth32_64 (v : BitVec 32) : (v.setWidth 64).setWidth 32 = v :=
  BitVec.setWidth_setWidth_of_le v (by decide)

theorem lsr6_zext32_of_lt32 {len : Nat} (hlen : len < 2 ^ 32) {x : BitVec 64}
    (hx : x.truncate 32 = BitVec.ofNat 32 len) :
    (x.truncate 32 >>> 6).zeroExtend 64 = BitVec.ofNat 64 (len / 64) := by
  rw [hx]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem add64_lsr6_eq {x : BitVec 64} {n : Nat} (hx : x.toNat = n) (hmax : n + 64 < 2 ^ 64) :
    (x + 64#64) >>> 6 = BitVec.ofNat 64 ((n + 64) / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, hx]
  rw [Nat.mod_eq_of_lt hmax, Nat.mod_eq_of_lt (by omega : (n + 64) / 64 < 2 ^ 64)]

theorem pos_div64_beq_zero_false {n : Nat} (hge : 64 ≤ n) (hmax : n + 64 < 2 ^ 64) :
    (BitVec.ofNat 64 ((n + 64) / 64) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]; intro h; have htn := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at htn; omega

/-! ## 3. `libcrux_sha2::hacl::sha256_init` (`78` Instructions) -/

@[expose] def haclSha256InitUninitSpec (stA : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = stA ∧ 8 ≤ rb.x1.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsToUninit stA 32
  post := fun _ _ =>
    ptsTo stA .full (shaStateBytes sha256IV)

@[expose] def haclSha256InitSpec (stA : BitVec 64) (old : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = stA ∧ 8 ≤ rb.x1.toNat ∧ old.length = 32 ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo stA .full old
  post := fun _ _ =>
    ptsTo stA .full (shaStateBytes sha256IV)

#derive_abi_frames haclSha256InitSpec

local macro "step_beq_gt" hx:term : tactic =>
  `(tactic| ((try sym_steps); sym_branch hb; · exact False.elim (not_beq64_of_ge $hx (heq := hb))))
local macro "step_bls_gt" hx:term : tactic =>
  `(tactic| ((try sym_steps); sym_branch hb; · exact False.elim (not_bls64_of_ge $hx (hls := hb))))

section InitOk
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

theorem hacl_sha256_init_uninit_sym_ok (stA : BitVec 64)
    (hsym : pl.symAddr haclSha256InitSym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl) :
    AbiCallOk onExit (pl.symAddr haclSha256InitSym) ctx (haclSha256InitUninitSpec stA) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclSha256InitUninitSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1_ge8, _⟩ => ?_
  subst hx0; sym_stack_alloc 16
  step_beq_gt hx1_ge8; step_beq_gt hx1_ge8; step_bls_gt hx1_ge8; step_beq_gt hx1_ge8
  step_bls_gt hx1_ge8; step_beq_gt hx1_ge8; step_bls_gt hx1_ge8; step_beq_gt hx1_ge8
  sym_steps; sym_stack_free; sym_ret
  rw [ptsTo_shaStateBytes_eq_cells32 rb0.x0 .full sha256IV]
  dsimp only [sha256IV, Vector.toList, List.getD_cons_zero, List.getD_cons_succ]; sep_frame

theorem hacl_sha256_init_sym_ok (stA : BitVec 64) (old : List (BitVec 8))
    (hsym : pl.symAddr haclSha256InitSym = pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl) :
    AbiCallOk onExit (pl.symAddr haclSha256InitSym) ctx (haclSha256InitSpec stA old) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclSha256InitSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1_ge8, hold32, hbnd_st⟩ => ?_
  refine Reaches.mono_pre (P' := ptsTo stA .full old ∗ (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 16))
    (by sep_perm) (Reaches.uninit_of_ptsTo_head rfl hold32 ?_)
  have hok := (hacl_sha256_init_uninit_sym_ok (onExit := onExit) stA hsym hcode) rb0 16 hsp (Nat.le_refl 16)
  dsimp only [haclSha256InitUninitSpec] at hok
  have hp : rb0.x0 = stA ∧ 8 ≤ rb0.x1.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64 := ⟨hx0, hx1_ge8, hbnd_st⟩
  exact Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)) hok

end InitOk

/-! ## 4. `libcrux_sha2::hacl::sha256_finish` (`79` Instructions) -/

@[expose] def haclSha256FinishUninitSpec (stA : BitVec 64) (dqSt : Dfrac) (st : ShaState)
    (dstA : BitVec 64) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = stA ∧ 8 ≤ rb.x1.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64 ∧
      rb.x2 = dstA ∧ 32 ≤ rb.x3.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo stA dqSt (shaStateBytes st) ∗ ptsToUninit dstA 32
  post := fun _ _ =>
    ptsTo stA dqSt (shaStateBytes st) ∗ ptsTo dstA .full (st.toList.flatMap (toBEBytes 4))

#derive_abi_frames haclSha256FinishUninitSpec

@[expose] def haclSha256FinishSpec (stA : BitVec 64) (dqSt : Dfrac) (st : ShaState)
    (dstA : BitVec 64) (dst : List (BitVec 8)) : AbiSpec where
  stackNeed := 16
  pre := fun rb =>
    ⌜rb.x0 = stA ∧ 8 ≤ rb.x1.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64 ∧
      rb.x2 = dstA ∧ 32 ≤ rb.x3.toNat ∧ 32 ≤ dst.length ∧ dstA.toNat + dst.length ≤ 2 ^ 64⌝ ∗
    ptsTo stA dqSt (shaStateBytes st) ∗ ptsTo dstA .full dst
  post := fun _ _ =>
    ptsTo stA dqSt (shaStateBytes st) ∗
    ptsTo dstA .full (st.toList.flatMap (toBEBytes 4) ++ dst.drop 32)

#derive_abi_frames haclSha256FinishSpec

private theorem ptsTo_beState_eq_rev32_pairs (dstA : BitVec 64) (st : ShaState) :
    ptsTo dstA .full (st.toList.flatMap (toBEBytes 4)) =
      (ptsTo dstA .full (leBytes32 ((rev32_64 ((st.toList.getD 0 0#32).zeroExtend 64)).truncate 32) ++
         leBytes32 ((rev32_64 ((st.toList.getD 1 0#32).zeroExtend 64)).truncate 32)) ∗
       ptsTo (dstA + 8#64) .full (leBytes32 ((rev32_64 ((st.toList.getD 2 0#32).zeroExtend 64)).truncate 32) ++
         leBytes32 ((rev32_64 ((st.toList.getD 3 0#32).zeroExtend 64)).truncate 32)) ∗
       ptsTo (dstA + 16#64) .full (leBytes32 ((rev32_64 ((st.toList.getD 4 0#32).zeroExtend 64)).truncate 32) ++
         leBytes32 ((rev32_64 ((st.toList.getD 5 0#32).zeroExtend 64)).truncate 32)) ∗
       ptsTo (dstA + 24#64) .full (leBytes32 ((rev32_64 ((st.toList.getD 6 0#32).zeroExtend 64)).truncate 32) ++
         leBytes32 ((rev32_64 ((st.toList.getD 7 0#32).zeroExtend 64)).truncate 32))) := by
  rcases st with ⟨ws, hst⟩
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    (try simp at hst)
  let b (w : BitVec 32) := leBytes32 ((rev32_64 (w.zeroExtend 64)).truncate 32)
  have h4 (x : BitVec 32) : (b x).length = 4 := by simp [b, AtomSep.Pure.leBytes32_length]
  have h8 (x y : BitVec 32) : (b x ++ b y).length = 8 := by simp [h4]
  change ptsTo dstA .full ([w0, w1, w2, w3, w4, w5, w6, w7].flatMap (toBEBytes 4)) =
    (ptsTo dstA .full (b w0 ++ b w1) ∗ ptsTo (dstA + 8#64) .full (b w2 ++ b w3) ∗
     ptsTo (dstA + 16#64) .full (b w4 ++ b w5) ∗ ptsTo (dstA + 24#64) .full (b w6 ++ b w7))
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, ← leBytes32_rev32_eq_toBEBytes_4]
  rw [show b w0 ++ (b w1 ++ (b w2 ++ (b w3 ++ (b w4 ++ (b w5 ++ (b w6 ++ b w7)))))) =
      (b w0 ++ b w1) ++ ((b w2 ++ b w3) ++ ((b w4 ++ b w5) ++ (b w6 ++ b w7))) by simp only [List.append_assoc],
      ptsTo_append (bs1 := b w0 ++ b w1) (by simp [h4]), h8,
      ptsTo_append (bs1 := b w2 ++ b w3) (by simp [h4]), h8,
      ptsTo_append (bs1 := b w4 ++ b w5) (by simp [h4]), h8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

section FinishOk
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

theorem hacl_sha256_finish_uninit_sym_ok (stA : BitVec 64) (dqSt : Dfrac) (st : ShaState) (dstA : BitVec 64)
    (hsym : pl.symAddr haclSha256FinishSym =
      pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl) :
    AbiCallOk onExit (pl.symAddr haclSha256FinishSym) ctx (haclSha256FinishUninitSpec stA dqSt st dstA) := by
  rw [hsym]; apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclSha256FinishUninitSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1_ge8, _, hx2, hx3_ge32, _⟩ => ?_
  subst hx0 hx2
  conv => arg 3; rw [ptsTo_shaStateBytes_eq_cells32 rb0.x0 dqSt st]
  sym_stack_alloc 16
  step_beq_gt hx1_ge8; step_beq_gt hx1_ge8; step_bls_gt hx1_ge8; step_beq_gt hx1_ge8
  step_bls_gt hx1_ge8; step_beq_gt hx1_ge8; step_bls_gt hx1_ge8; step_beq_gt hx1_ge8
  step_bls_gt hx3_ge32
  sym_steps; sym_stack_free; sym_ret
  rw [ptsTo_shaStateBytes_eq_cells32 rb0.x0 dqSt st, ptsTo_beState_eq_rev32_pairs rb0.x2 st]
  sep_frame

private theorem length_flatMap_toBEBytes4 (st : ShaState) :
    (st.toList.flatMap (toBEBytes 4)).length = 32 := by
  rcases st with ⟨_ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | ⟨w7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩, hst⟩ <;>
    (try simp at hst); rfl

theorem hacl_sha256_finish_sym_ok (stA : BitVec 64) (dqSt : Dfrac) (st : ShaState)
    (dstA : BitVec 64) (dst : List (BitVec 8))
    (hsym : pl.symAddr haclSha256FinishSym =
      pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom.id)
    (hcode : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl) :
    AbiCallOk onExit (pl.symAddr haclSha256FinishSym) ctx (haclSha256FinishSpec stA dqSt st dstA dst) := by
  apply AbiCallOk.of_exact_stack; intro rb0 hsp; dsimp only [haclSha256FinishSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1_ge8, hbnd_st, hx2, hx3_ge32, hdst32, hbnd_dst⟩ => ?_
  conv => arg 3; rw [ptsTo_take_drop dstA .full dst hdst32 (by omega)]
  refine Reaches.mono_pre
    (P' := ptsTo dstA .full (dst.take 32) ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 16 ∗ ptsTo stA dqSt (shaStateBytes st) ∗
        ptsTo (dstA + 32#64) .full (dst.drop 32))) (by sep_perm)
    (Reaches.uninit_of_ptsTo_head rfl (List.length_take_of_le hdst32) ?_)
  have hok := Reaches.frame (ptsTo (dstA + 32#64) .full (dst.drop 32))
    ((hacl_sha256_finish_uninit_sym_ok (onExit := onExit) stA dqSt st dstA hsym hcode) rb0 16 hsp (Nat.le_refl 16))
  dsimp only [haclSha256FinishUninitSpec] at hok
  have hp : rb0.x0 = stA ∧ 8 ≤ rb0.x1.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64 ∧
      rb0.x2 = dstA ∧ 32 ≤ rb0.x3.toNat ∧ dstA.toNat + 32 ≤ 2 ^ 64 :=
    ⟨hx0, hx1_ge8, hbnd_st, hx2, hx3_ge32, by omega⟩
  refine Reaches.mono_post (fun pc' => ?_)
    (Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)) hok)
  rw [ptsTo_append (by rw [length_flatMap_toBEBytes4, List.length_drop]; omega),
      length_flatMap_toBEBytes4, sepConj_assoc, sepExists_sepConj_left]
  exact sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans (by sep_perm) (sepExists_intro _ rb'))

end FinishOk

/-! ## 5. `libcrux_sha2::hacl::sha256_update_nblocks` (`35` Instructions) -/

@[expose] def haclSha256UpdateNblocksSpec (len : Nat)
    (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState) : AbiSpec where
  stackNeed := 224
  pre := fun rb =>
    ⌜len < 2 ^ 32 ∧ rb.x0.truncate 32 = BitVec.ofNat 32 len ∧
      rb.x1 = blkA ∧ rb.x2.toNat = bs.length ∧ len ≤ bs.length ∧
      bs.length + 64 < 2 ^ 64 ∧ blkA.toNat + bs.length ≤ 2 ^ 64 ∧
      rb.x3 = stA ∧ 8 ≤ rb.x4.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64⌝ ∗
    ptsTo blkA dqBlk bs ∗ ptsTo stA .full (shaStateBytes st)
  post := fun _ _ =>
    ptsTo blkA dqBlk bs ∗
    ptsTo stA .full (shaStateBytes
      ((chunks64 (bs.take (64 * (len / 64)))).foldl sha256CompressState st))

#derive_abi_frames haclSha256UpdateNblocksSpec

open GeneratedLean.VDec.HaclSha256UpdateNblocksDecomp (
  haclSha256UpdateNblocksMachCFG haclSha256UpdateNblocksHints haclSha256UpdateNblocksIR
  haclSha256UpdateNblocks_decompiled haclSha256UpdateNblocks_all64
)

private def nblocksCallees (pl : LinkPlacement) : VDec.IR.CalleeEnv :=
  VDec.Lift.calleeEnvOfList pl haclSha256UpdateNblocksMachCFG.symSigs
    [fun s => ∃ blkA dqBlk bs stA st, s = VDec.Lift.abiCallSpec 4 0 (haclSha256UpdateSpec blkA dqBlk bs stA st)]

private theorem nblocks_ir_step {pl ab dqBlk stA stLen curA curLen curBs curSt R rem post}
    (hstLen : 8 ≤ stLen.toNat) (hbnd_st : stA.toNat + 32 ≤ 2 ^ 64)
    (hbs64 : 64 ≤ curBs.length) (hbs_max : curBs.length + 64 < 2 ^ 64)
    (hbnd_blk : curA.toNat + curBs.length ≤ 2 ^ 64) (hlen : curLen.toNat = curBs.length)
    (hnext : ∀ b : Bool, ((BitVec.ofNat 64 (rem + 1) - 1#64 != 0#64) = b) →
      let P' := ptsTo curA dqBlk curBs ∗ ptsTo stA .full (shaStateBytes (sha256CompressState curSt (curBs.take 64))) ∗ R
      if b then VDec.IR.IRReaches haclSha256UpdateNblocksIR (nblocksCallees pl) ab post 2
        [.i64 (BitVec.ofNat 64 ((curBs.length + 64) / 64) - 1#64), .i64 (curA + 64#64),
         .i64 (curLen - 64#64), .i64 stA, .i64 stLen, .i64 (BitVec.ofNat 64 (rem + 1) - 1#64)] P'
      else VDec.IR.IRReaches haclSha256UpdateNblocksIR (nblocksCallees pl) ab post 4 [] P') :
    VDec.IR.IRReaches haclSha256UpdateNblocksIR (nblocksCallees pl) ab post 2
      [.i64 (BitVec.ofNat 64 ((curBs.length + 64) / 64)), .i64 curA, .i64 curLen,
       .i64 stA, .i64 stLen, .i64 (BitVec.ofNat 64 (rem + 1))]
      (ptsTo curA dqBlk curBs ∗ ptsTo stA .full (shaStateBytes curSt) ∗ R) := by
  ir_enter; ir_branch_bv hcap
  · exfalso; rw [pos_div64_beq_zero_false hbs64 hbs_max] at hcap; exact Bool.false_ne_true hcap
  · ir_enter
    apply VDec.IR.wpOps_call0 (spec := VDec.Lift.abiCallSpec 4 0 (haclSha256UpdateSpec curA dqBlk curBs stA curSt)) (R := R)
    · exact ⟨curA, dqBlk, curBs, stA, curSt, rfl⟩
    · ir_abi_simp; dsimp only [haclSha256UpdateSpec]
      have hp : curA = curA ∧ curLen.toNat = curBs.length ∧ 64 ≤ curBs.length ∧
          curA.toNat + curBs.length ≤ 2 ^ 64 ∧ stA = stA ∧ 8 ≤ stLen.toNat ∧ stA.toNat + 32 ≤ 2 ^ 64 :=
        ⟨rfl, hlen, hbs64, hbnd_blk, rfl, hstLen, hbnd_st⟩
      exact Entails.trans (pure_sepConj_intro_left hp Entails.rfl) (by sep_perm)
    · ir_abi_simp; dsimp only [haclSha256UpdateSpec]; ir_pure; ir_branch_bv hloop
      · exact VDec.IR.IRReaches.conseq (by sep_perm) (hnext true hloop)
      · exact VDec.IR.IRReaches.conseq (by sep_perm) (hnext false hloop)

private theorem nblocks_ir_loop {pl ab dqBlk stA stLen}
    (hstLen : 8 ≤ stLen.toNat) (hbnd_st : stA.toNat + 32 ≤ 2 ^ 64) (rem : Nat) :
    ∀ (curA curLen : BitVec 64) (curBs : List (BitVec 8)) (curSt : ShaState) (R : SepProp),
      rem + 1 < 2 ^ 32 → 64 * (rem + 1) ≤ curBs.length → curBs.length + 64 < 2 ^ 64 →
      curA.toNat + curBs.length ≤ 2 ^ 64 → curLen.toNat = curBs.length →
      VDec.IR.IRReaches haclSha256UpdateNblocksIR (nblocksCallees pl) ab
        (fun rv => ⌜rv = []⌝ ∗ ptsTo curA dqBlk curBs ∗
          ptsTo stA .full (shaStateBytes ((chunks64 (curBs.take (64 * (rem + 1)))).foldl sha256CompressState curSt)) ∗ R)
        2 [.i64 (BitVec.ofNat 64 ((curBs.length + 64) / 64)), .i64 curA, .i64 curLen,
           .i64 stA, .i64 stLen, .i64 (BitVec.ofNat 64 (rem + 1))]
        (ptsTo curA dqBlk curBs ∗ ptsTo stA .full (shaStateBytes curSt) ∗ R) := by
  induction rem with
  | zero =>
    intro curA curLen curBs curSt R _ hbs_ge hbs_max hbnd_blk hlen
    refine nblocks_ir_step hstLen hbnd_st (by omega) hbs_max hbnd_blk hlen fun b hb => ?_
    cases b
    · ir_enter
      rw [chunks64_exact_one (curBs.take 64) (List.length_take_of_le (by omega)), List.foldl_cons, List.foldl_nil]
      exact Entails.trans (pure_sepConj_intro_left (φ := ([] : List VDec.IR.Val) = []) rfl Entails.rfl) (by sep_perm)
    · exfalso; simp at hb
  | succ rem' ih =>
    intro curA curLen curBs curSt R hrem32 hbs_ge hbs_max hbnd_blk hlen
    refine nblocks_ir_step hstLen hbnd_st (by omega) hbs_max hbnd_blk hlen fun b hb => ?_
    cases b
    · exfalso; simp only [bne_eq_false_iff_eq] at hb
      have htn := congrArg BitVec.toNat hb; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat] at htn; omega
    · have hsplit := ptsTo_take_drop curA dqBlk curBs (k := 64) (by omega) (by omega)
      rw [show BitVec.ofNat 64 (rem' + 1 + 1) - 1#64 = BitVec.ofNat 64 (rem' + 1) by bv_omega,
          show BitVec.ofNat 64 ((curBs.length + 64) / 64) - 1#64 = BitVec.ofNat 64 (((curBs.drop 64).length + 64) / 64) by
            rw [List.length_drop]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega]
      refine VDec.IR.IRReaches.mono_post (fun rv => ?_)
        (VDec.IR.IRReaches.conseq (by rw [hsplit]; sep_perm)
          (ih (curA + 64#64) (curLen - 64#64) (curBs.drop 64)
            (sha256CompressState curSt (curBs.take 64)) (ptsTo curA dqBlk (curBs.take 64) ∗ R)
            (by omega) (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
            (by rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, List.length_drop, Nat.mod_eq_of_lt (by omega)]; omega)
            (by rw [List.length_drop, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 64 ≤ curLen.toNat; omega), hlen]; rfl)))
      rw [chunks64_take_succ_blocks curBs (rem' + 1) hbs_ge, List.foldl_cons, hsplit]; sep_perm

theorem hacl_sha256_update_nblocks_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (len : Nat) (blkA : BitVec 64) (dqBlk : Dfrac) (bs : List (BitVec 8))
    (stA : BitVec 64) (st : ShaState)
    (hsym : pl.symAddr haclSha256UpdateNblocksSym =
      pl.atomAddr rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom.id)
    (hcode_nb : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl)
    (hcode_upd : ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom pl)
    (hven : pl.veneerAt rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom.id 0x48 = none) :
    AbiCallOk onExit (pl.symAddr haclSha256UpdateNblocksSym) ctx
      (haclSha256UpdateNblocksSpec len blkA dqBlk bs stA st) := by
  rw [hsym]
  have hcallees : VDec.Lift.CalleeAbiEnv onExit
      rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom pl ctx 160
      haclSha256UpdateNblocksMachCFG.symSigs (nblocksCallees pl) :=
    VDec.Lift.calleeAbiEnv_1
      (VDec.Lift.calleeEntryOk_abi_atom rfl
        (fun r hr hk ht => by
          rw [(by decide : ∀ r ∈ rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom.relocs,
            (r.kind = .call26 ∨ r.kind = .jump26) →
            r.target = .atom rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom.id 0 → r.offset = 0x48)
            r hr hk ht]; exact hven)
        (fun _ ⟨blkA', dqBlk', bs', stA', st', hs⟩ =>
          ⟨_, hs, {}, Nat.le_refl _, hacl_sha256_update_atom_ok blkA' dqBlk' bs' stA' st' hcode_upd⟩))
  refine VDec.Lift.liftFnAtom_abi_sound_withMaxCalleeStack
    rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
    haclSha256UpdateNblocksMachCFG haclSha256UpdateNblocksHints haclSha256UpdateNblocksIR
    (nblocksCallees pl) _ 5 0 160 hcode_nb
    haclSha256UpdateNblocks_decompiled haclSha256UpdateNblocks_all64
    rfl rfl rfl rfl {} hcallees ?_
  apply VDec.Lift.irFnOk_abi5; intro ab a0 a1 a2 a3 a4
  apply VDec.Lift.irReaches_noAllocas rfl; dsimp only [haclSha256UpdateNblocksSpec]
  apply VDec.IR.IRReaches.pure_left
  rintro ⟨hlen32, hx0_w, rfl, hx2, hlen_le, hbs_max, hbnd_blk, rfl, hx4, hbnd_st⟩
  ir_enter; ir_branch_bv hcbz
  · ir_enter; ir_abi_simp
    have hdiv0 : len / 64 = 0 := by
      have hz := lsr6_zext32_of_lt32 hlen32 hx0_w; rw [beq_iff_eq.mp hcbz] at hz
      have htn := congrArg BitVec.toNat hz; simp only [BitVec.setWidth_zero, BitVec.toNat_ofNat] at htn; omega
    rw [hdiv0, Nat.mul_zero, List.take_zero, chunks64_of_length_lt (by decide), List.foldl_nil]; sep_frame
  · have hge64 : 64 ≤ len := by
      by_contra hlt; have hz := lsr6_zext32_of_lt32 hlen32 hx0_w; rw [Nat.div_eq_of_lt (by omega)] at hz
      exact (beq_eq_false_iff_ne.mp hcbz) ((setWidth32_64 _).symm.trans (congrArg (BitVec.setWidth 32) hz))
    ir_enter
    rw [add64_lsr6_eq hx2 hbs_max, lsr6_zext32_of_lt32 hlen32 hx0_w, show len / 64 = (len / 64 - 1) + 1 by omega]
    refine VDec.IR.IRReaches.mono_post (fun rv => ?_)
      (VDec.IR.IRReaches.conseq (by sep_perm)
        (nblocks_ir_loop (dqBlk := dqBlk) hx4 hbnd_st (len / 64 - 1) a1 a2 bs st emp
          (by omega) (by have := Nat.mul_div_le len 64; omega) hbs_max hbnd_blk hx2))
    apply pure_sepConj_elim_left; rintro rfl; ir_abi_simp; sep_frame

end LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase
