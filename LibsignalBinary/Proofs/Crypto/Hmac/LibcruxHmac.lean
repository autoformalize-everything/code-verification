/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust
public import VerifiedLibraries.Mallocng.Proofs.Iface
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlShims
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed
public import GeneratedLean.CryptoAtoms -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclPure -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Sha2.HaclApi -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.IR.BV
import ProofLib.VDec.V2
import GeneratedLean.VDec.LibcruxHmacDecomp
import LibsignalBinary.Proofs.Crypto.V2Helpers
import LibsignalBinary.Proofs.Runtime.AllocShims

/-!
# Verification of `libcrux_hmac::hmac` (`Algorithm::Sha256`) (`Crypto.Hmac.LibcruxHmac`)

Proves `AbiCallOk` for `_RNvCshkD2QSGMpml_12libcrux_hmac4hmac` on the `Algorithm::Sha256` path
via ProofLib V2 (`ProofLib.VDec.V2` + `ProofLib.ABI.V2` + `ProofLib.IPM`) over
`GeneratedLean.VDec.LibcruxHmacDecomp`, establishing equivalence to
`CryptoGames.HMAC.hmacWith sha256CompressState` (`LibsignalBinary`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac AbiCallOk Reaches
  emp ptsTo ptsToU64 ptsToUninit Entails
  ptsTo_append affine_elim sepConj_mono
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded roDataAtomLoaded_noRelocs)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt AtomVeneersLoaded atomVeneersLoaded_of_noVeneers)
open AtomSep.IPM (ptsTo_reclaim_len)
open AtomSep.IPM.EnvsEntails (ptsToUninit_merge_entails)
open CryptoGames.HMAC (ShaState sha256IV toBEBytes chunks64 sha256With hmacWith)
open VDec.IR (AllocaId Val evalSimdThreeSameVal)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg wpBlock liftFn_abiCallOk_decompiled_withMaxCalleeStack)
open VerifiedLibraries.MuslRust (memcpyAtom memcpySpec memcpy_sym_ok)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (
  rustAllocSym rustDeallocSym rustAllocZeroedSym rustNoAllocShimSym
  rustNoAllocShimSpec rdlAllocSpec rdlAllocZeroedSpec callocNonOomSpec
)
open LibsignalBinary.Generated.Crypto (
  rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_updateAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocksAtom
  rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom
  libcrux_hmac_cst16_off80Atom libcrux_hmac_cst16_off90Atom
)
open LibsignalBinary.Proofs.HookDischarge.CryptoSha256.Sha256Math (sha256CompressState)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclPure (
  shaStateBytes length_shaStateBytes chunks64_of_length_lt chunks64_exact_one
  sha256With_length hmacWith_length haclUpdateLastState
  libcruxHmacKeyBlock libcruxHmacKeyBlock_eq libcruxHmacKeyBlock_length
  libcruxHmacInnerPure libcruxHmacInnerPure_eq_sha256With libcruxHmacPure_eq_hmacWith
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApiBase (
  HaclSha256LoadedCtx bytes64_chunks4
  haclSha256InitSpec hacl_sha256_init_sym_ok
  haclSha256FinishSpec hacl_sha256_finish_sym_ok
  haclSha256FinishUninitSpec hacl_sha256_finish_uninit_sym_ok
  haclSha256UpdateNblocksSpec hacl_sha256_update_nblocks_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Sha2.HaclApi (
  haclSha256UpdateLastSpec hacl_sha256_update_last_sym_ok
  haclHash256Spec hacl_hash_256_sym_ok
)
open LibsignalBinary.Proofs.Crypto.Hmac.HmacHelpers (
  libcruxHmacSym LibcruxHmacPlacement LibcruxHmacCtx
  EncodeTagOpt hmacTagOutLen hmacTagOutLen_le_32
  hmacPhysCost hmacSlotsCost hmacStackNeed freePhysRefund_64
  libcruxHmacSha256Spec libcruxHmacSha256VecSpec
)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_no_alloc_shim_in_runtime_ctx rust_alloc_in_runtime_ctx
  rust_dealloc_block_in_runtime_ctx rust_alloc_zeroed_in_runtime_ctx
)
open GeneratedLean.VDec.LibcruxHmacDecomp (
  libcruxHmacMachCFG libcruxHmacHints libcruxHmacIR libcruxHmac_decompiled
  libcruxHmac_ir_42
)
open LibsignalBinary.Proofs.Crypto.V2Helpers (
  gprLocs_0 gprLocs_1 gprLocs_2 gprLocs_3 gprLocs_4 gprLocs_5 gprLocs_6
  cSig cCallSpec fnSpec_c shimCallSpec shim_fnSpec vdec_simdEor16b
  ptsTo_take_drop_eq uninitChunks ptsToUninit_zero_eq_chunks staticCallCfgOf chk_c_of
)

/-! ## 1. Pure BitVec, SIMD `eor.16b`, & Memory Helpers -/

private theorem max_malloc_ge_64 : 64 ≤ MAX_MALLOC_REQ := by decide
private theorem max_malloc_ge_32 : 32 ≤ MAX_MALLOC_REQ := by decide

private theorem ptsTo_append4x16 (p : BitVec 64) (dq : Dfrac) {a b c d : List (BitVec 8)}
    (ha : a.length = 16) (hb : b.length = 16) (hc : c.length = 16) (hd : d.length = 16) :
    ptsTo p dq (a ++ b ++ c ++ d) =
      (ptsTo p dq a ∗ ptsTo (p + 16#64) dq b ∗ ptsTo (p + 32#64) dq c ∗ ptsTo (p + 48#64) dq d) := by
  rw [ptsTo_append (by simp [ha, hb, hc, hd]), ptsTo_append (by simp [ha, hb, hc]), ptsTo_append (by simp [ha, hb])]
  simp only [List.length_append, ha, hb, hc]
  rw [show BitVec.ofNat 64 (16 + 16) = 32#64 from rfl, show BitVec.ofNat 64 16 = 16#64 from rfl,
      show BitVec.ofNat 64 (16 + 16 + 16) = 48#64 from rfl]; sep_perm

private theorem ptsTo64_eq_4x16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (h : bs.length = 64) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) dq (leBytes128 (word128OfBytesLE bs 16)) ∗
       ptsTo (p + 32#64) dq (leBytes128 (word128OfBytesLE bs 32)) ∗
       ptsTo (p + 48#64) dq (leBytes128 (word128OfBytesLE bs 48))) := by
  conv_lhs => rw [bytes64_chunks4 bs h]
  exact ptsTo_append4x16 p dq (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)
    (AtomSep.Pure.leBytes128_length _) (AtomSep.Pure.leBytes128_length _)

private theorem ptsTo32_eq_2x16 (p : BitVec 64) (dq : Dfrac) {bs : List (BitVec 8)} (h : bs.length = 32) :
    ptsTo p dq bs =
      (ptsTo p dq (leBytes128 (word128OfBytesLE bs 0)) ∗
       ptsTo (p + 16#64) dq (leBytes128 (word128OfBytesLE bs 16))) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega),
      List.drop_zero, show (bs.drop 16).take 16 = bs.drop 16 from List.take_of_length_le (by simp [h])]
  exact ptsTo_take_drop_eq p dq bs (k := 16) (by omega) (by omega)

private theorem ptsTo_rep64_split (p : BitVec 64) {k : Nat} (hk : k ≤ 64) :
    ptsTo p .full (List.replicate 64 0#8) =
      (ptsTo p .full (List.replicate k 0#8) ∗
       ptsTo (p + BitVec.ofNat 64 k) .full (List.replicate (64 - k) 0#8)) := by
  conv_lhs => rw [show (64 : Nat) = k + (64 - k) by omega, List.replicate_add]
  rw [ptsTo_append (by simp; omega), List.length_replicate]

private theorem leBytes128_xor_rep16 (v c : BitVec 128) (b : BitVec 8)
    (hc : ∀ s : Fin 16, c.extractLsb' (8 * s.val) 8 = b) :
    leBytes128 (v ^^^ c) = (leBytes128 v).map (· ^^^ b) := by
  have he (off s : Nat) (hs : off = 0 ∨ off = 64) (h8 : s % 8 = 0) (hlt : s < 64) :
      ((v ^^^ c).extractLsb' off 64).extractLsb' s 8 =
        (v.extractLsb' off 64).extractLsb' s 8 ^^^ b := by
    rw [← hc ⟨(off + s) / 8, by omega⟩]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show s + i < 64 by omega, show off + (s + i) = 8 * ((off + s) / 8) + i by omega]
  have h64 (off : Nat) (hs : off = 0 ∨ off = 64) :
      leBytes64 ((v ^^^ c).extractLsb' off 64) = (leBytes64 (v.extractLsb' off 64)).map (· ^^^ b) := by
    unfold leBytes64; simp only [List.map_cons, List.map_nil]
    rw [he off 0 hs (by omega) (by omega), he off 8 hs (by omega) (by omega),
        he off 16 hs (by omega) (by omega), he off 24 hs (by omega) (by omega),
        he off 32 hs (by omega) (by omega), he off 40 hs (by omega) (by omega),
        he off 48 hs (by omega) (by omega), he off 56 hs (by omega) (by omega)]
  unfold leBytes128; rw [List.map_append, h64 0 (.inl rfl), h64 64 (.inr rfl)]

private theorem ptsTo64_xor_pad (p : BitVec 64) {bs : List (BitVec 8)} (h : bs.length = 64)
    (c : BitVec 128) (b : BitVec 8) (hc : ∀ s : Fin 16, c.extractLsb' (8 * s.val) 8 = b) :
    (ptsTo p .full (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs 0)) 0) c 0#128)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs 16)) 0) c 0#128)) ∗
     ptsTo (p + 32#64) .full (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs 32)) 0) c 0#128)) ∗
     ptsTo (p + 48#64) .full (leBytes128 (evalSimdThreeSameVal true true 0#2 3#5 (word128OfBytesLE (leBytes128 (word128OfBytesLE bs 48)) 0) c 0#128))) =
    ptsTo p .full (bs.map (· ^^^ b)) := by
  simp only [vdec_simdEor16b, AtomSep.Pure.word128OfBytesLE_leBytes128, leBytes128_xor_rep16 _ c b hc]
  have h16 (w : BitVec 128) : ((leBytes128 w).map (· ^^^ b)).length = 16 := by
    rw [List.length_map, AtomSep.Pure.leBytes128_length]
  conv_rhs => rw [bytes64_chunks4 bs h, List.map_append, List.map_append, List.map_append]
  exact (ptsTo_append4x16 p .full (h16 _) (h16 _) (h16 _) (h16 _)).symm

private theorem hmac_cst16_iv_ptsTo (p : BitVec 64) :
    (ptsTo p .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0)) 0)) ∗
     ptsTo (p + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0)) 0))) =
    ptsTo p .full (shaStateBytes sha256IV) := by
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hiv : leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off80Atom.bytes 0) ++
      leBytes128 (word128OfBytesLE libcrux_hmac_cst16_off90Atom.bytes 0) = shaStateBytes sha256IV := by decide
  rw [← hiv, ptsTo_append (by simp [AtomSep.Pure.leBytes128_length]), AtomSep.Pure.leBytes128_length]

private theorem ipm_cut (A : SepProp) {G : SepProp} : (A ∗ (A -∗ G)) ⊢ G := by
  iStart as [ha hw]; iApply hw; iExact ha

private theorem ipm_cut_bupd (A : SepProp) {G : SepProp} [AtomSep.IPM.ElimBupd G] :
    ((|==> A) ∗ (A -∗ G)) ⊢ G := by
  iStart as [ha hw]; iMod ha as ha; iApply hw; iExact ha

private theorem ptsTo_pair16_uninit_to_128 (p : BitVec 64) (a b : BitVec 128) :
    (ptsTo p .full (leBytes128 a) ∗ ptsTo (p + 16#64) .full (leBytes128 b) ∗
     ptsToUninit (p + 32#64) 96) ⊢ |==> ptsToUninit p 128 := by
  iStart as [hA [hB hC]]
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length a)) with [hA] as hA
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length b)) with [hB] as hB
  iModIntro
  rw [show ptsToUninit p 128 =
      (ptsToUninit p 16 ∗ ptsToUninit (p + 16#64) 16 ∗ ptsToUninit (p + 32#64) 96) by
    simpa only [uninitChunks, List.sum_cons, List.sum_nil, Nat.reduceAdd] using
      ptsToUninit_zero_eq_chunks p 16 16 [96] (by decide)]
  iFrame

private theorem roData_cst16 (atom : ObjDataAtom) (pl : LinkPlacement)
    (hr : atom.relocs = [] := by rfl) (hl : atom.bytes.length = atom.size := by decide)
    (h16 : atom.bytes.length = 16 := by decide) :
    RODataAtomLoaded atom pl ⊢
      ptsTo (pl.atomAddr atom.id) .discarded (leBytes128 (word128OfBytesLE atom.bytes 0)) := by
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), List.drop_zero, List.take_of_length_le (by omega)]
  exact roDataAtomLoaded_noRelocs hr hl

private theorem foldl_single_block (bs : List (BitVec 8)) (h : bs.length = 64) :
    (chunks64 (bs.take (64 * (64 / 64)))).foldl sha256CompressState sha256IV =
      sha256CompressState sha256IV bs := by
  rw [show 64 * (64 / 64) = 64 from rfl, List.take_of_length_le (by omega),
      chunks64_exact_one bs h, List.foldl_cons, List.foldl_nil]

private theorem bv_lsr32_of_lt32 {n : Nat} (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 n >>> 32 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; omega

private theorem tagSel_val {tagOpt : Option (BitVec 64)} {x5 x6 : BitVec 64} (htag : EncodeTagOpt tagOpt x5 x6) :
    let tagCand := if (x5.truncate 32 &&& 1#32) != 0#32 then x6 else 32#64
    (if decide (tagCand.toNat < 32) then tagCand else 32#64) = BitVec.ofNat 64 (hmacTagOutLen tagOpt) := by
  dsimp only; cases tagOpt with
  | none => dsimp only [EncodeTagOpt, hmacTagOutLen] at htag ⊢; rw [htag]; rfl
  | some n =>
    rcases htag with ⟨hb, hx6⟩; rw [hx6, hb]; dsimp only [hmacTagOutLen, Nat.min_def]
    by_cases hlt : n.toNat < 32
    · simp [hlt, Nat.le_of_lt hlt]
    · by_cases heq : n.toNat = 32
      · have : n = 32#64 := BitVec.eq_of_toNat_eq heq; subst this; rfl
      · simp [hlt, show ¬(n.toNat ≤ 32) by omega]

private theorem hmac_nonempty_nblk_arith {L : Nat} (hpos : 0 < L) (hlt32 : L < 2 ^ 32) :
    let w8 : BitVec 32 := BitVec.ofNat 32 L
    let w12 : BitVec 32 := w8 >>> 6
    let w9 : BitVec 32 := w12 - 1#32
    let cond : Bool := decide (1 ≤ w12.toNat) && ((w8 &&& 0x3f#32) == 0#32)
    let w25 : BitVec 32 := (if cond then w9 else w12) <<< 6
    let w26 : BitVec 32 := if cond then w8 - (w9 <<< 6) else w8 &&& 0x3f#32
    let nblk : Nat := 64 * ((L - 1) / 64)
    w25 = BitVec.ofNat 32 nblk ∧ w26 = BitVec.ofNat 32 (L - nblk) ∧
    nblk < L ∧ 1 ≤ L - nblk ∧ L - nblk ≤ 64 := by
  dsimp only
  have hw8 : (BitVec.ofNat 32 L).toNat = L := Nat.mod_eq_of_lt hlt32
  have hlsr : (BitVec.ofNat 32 L >>> 6).toNat = L / 64 := by
    rw [BitVec.toNat_ushiftRight, hw8, Nat.shiftRight_eq_div_pow]
  have hand : (BitVec.ofNat 32 L &&& 0x3f#32).toNat = L % 64 := by
    rw [BitVec.toNat_and, hw8, show (0x3f#32 : BitVec 32).toNat = 2 ^ 6 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
  by_cases hrem : L % 64 = 0
  · have hmask : (BitVec.ofNat 32 L &&& 0x3f#32 == 0#32) = true :=
      beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (by rw [hand, hrem]; rfl))
    have hshl : (((BitVec.ofNat 32 L >>> 6) - 1#32) <<< 6).toNat = (L / 64 - 1) * 64 := by
      rw [BitVec.toNat_shiftLeft,
          BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hlsr, show (1#32 : BitVec 32).toNat = 1 from rfl]; omega),
          hlsr, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by omega)
    simp only [hlsr, show 1 ≤ L / 64 by omega, decide_true, hmask, Bool.and_self, ↓reduceIte]
    refine ⟨BitVec.eq_of_toNat_eq (by rw [hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hw8, hshl]; omega),
            hw8, hshl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega),
      by omega, by omega, by omega⟩
  · have hmask : (BitVec.ofNat 32 L &&& 0x3f#32 == 0#32) = false :=
      beq_eq_false_iff_ne.mpr fun heq => hrem (by simpa [hand] using congrArg BitVec.toNat heq)
    simp only [hmask, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    refine ⟨BitVec.eq_of_toNat_eq (by
        rw [BitVec.toNat_shiftLeft, hlsr, show L / 64 = (L - 1) / 64 by omega,
            Nat.shiftLeft_eq, Nat.mul_comm, BitVec.toNat_ofNat]),
      BitVec.eq_of_toNat_eq (by
        rw [hand, show L - 64 * ((L - 1) / 64) = L % 64 by omega, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : L % 64 < 2 ^ 32)]),
      by omega, by omega, by omega⟩

/-! ## 2. Shared Proof Context -/

/-- Bundled invariant parameters shared across `hmac_blk42_ok` and `hmac_blk27_ok`. -/
private structure HmacCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  heap : Nat → Nat → SepProp
  block : BitVec 64 → Nat → SepProp
  (sretPtr keyPtr dataPtr x5 x6 : BitVec 64)
  (dqKey dqData : Dfrac)
  (key data : List (BitVec 8))
  tagOpt : Option (BitVec 64)
  (physAvail slotsAvail callocStack mallocStack freeStack mcs : Nat)
  hpl : LibcruxHmacPlacement pl
  hhmac : ctx ⊢ LibcruxHmacCtx pl
  hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl
  hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id
  hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec
  halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack)
  hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
    (freeBlockBudgetSpec heap block ptr req p s freeStack)
  (hphys : hmacPhysCost ≤ physAvail) (hslots : hmacSlotsCost ≤ slotsAvail)
  htag : EncodeTagOpt tagOpt x5 x6
  (hmcs480 : 480 ≤ mcs) (hmcsCal : Nat.max 48 callocStack ≤ mcs)
  (hmcsMal : mallocStack ≤ mcs) (hmcsFre : freeStack ≤ mcs)

private structure PadPtrs where
  (k i o : BitVec 64)
  (hk : k ≠ 0#64) (hi : i ≠ 0#64) (ho : o ≠ 0#64)
  (hib : i.toNat + 64 ≤ 2 ^ 64) (hob : o.toNat + 64 ≤ 2 ^ 64)

namespace HmacCtx

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private abbrev cfg (H : HmacCtx onExit pl ctx) : CallCfg :=
  CallCfg.ofFn pl libcruxHmacMachCFG libcruxHmacHints H.mcs .sysv

private abbrev tagCand (H : HmacCtx onExit pl ctx) : BitVec 64 :=
  if (H.x5.truncate 32 &&& 1#32) != 0#32 then H.x6 else 32#64

private abbrev k0 (H : HmacCtx onExit pl ctx) : List (BitVec 8) :=
  libcruxHmacKeyBlock sha256CompressState H.key

private abbrev ipad (H : HmacCtx onExit pl ctx) : List (BitVec 8) := H.k0.map (· ^^^ 0x36#8)
private abbrev opad (H : HmacCtx onExit pl ctx) : List (BitVec 8) := H.k0.map (· ^^^ 0x5c#8)
private abbrev p3 (H : HmacCtx onExit pl ctx) : Nat := H.physAvail - 3 * mallocPhysCost 64
private abbrev s3 (H : HmacCtx onExit pl ctx) : Nat := H.slotsAvail - 3 * mallocSlotsCost 64

private theorem hk0_len (H : HmacCtx onExit pl ctx) : H.k0.length = 64 :=
  libcruxHmacKeyBlock_length sha256CompressState H.key
private theorem hipad_len (H : HmacCtx onExit pl ctx) : H.ipad.length = 64 := by
  rw [List.length_map, H.hk0_len]
private theorem hopad_len (H : HmacCtx onExit pl ctx) : H.opad.length = 64 := by
  rw [List.length_map, H.hk0_len]

private abbrev PadBufs (H : HmacCtx onExit pl ctx) (P : PadPtrs) (ipadBytes : List (BitVec 8)) : SepProp :=
  ptsTo P.k .full H.k0 ∗ H.block P.k 64 ∗
  ptsTo P.i .full ipadBytes ∗ H.block P.i 64 ∗
  ptsTo P.o .full H.opad ∗ H.block P.o 64 ∗
  ptsToUninit H.sretPtr 24

private theorem ab64_bnd {p : BitVec 64} (h : p.toNat + 128 ≤ 2 ^ 64) : (p + 64#64).toNat + 32 ≤ 2 ^ 64 := by
  rw [BitVec.toNat_add, show (64#64 : BitVec 64).toNat = 64 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

private theorem hhacl (H : HmacCtx onExit pl ctx) : ctx ⊢ HaclSha256LoadedCtx pl :=
  Entails.trans H.hhmac (by unfold LibcruxHmacCtx; sep_cancel)
private theorem hcode_init (H : HmacCtx onExit pl ctx) :
    ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_initAtom pl :=
  Entails.trans H.hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)
private theorem hcode_fin (H : HmacCtx onExit pl ctx) :
    ctx ⊢ CodeAtomLoaded rNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finishAtom pl :=
  Entails.trans H.hhacl (by unfold HaclSha256LoadedCtx; sep_cancel)

private abbrev chk_c (H : HmacCtx onExit pl ctx) (idx nArgs nRets sn : Nat) (hsn : sn ≤ H.mcs)
    (hfit : VDec.V2.arm64V2Arch.checkCall (staticCallCfgOf libcruxHmacMachCFG libcruxHmacHints)
      (some idx) nArgs nRets (cSig nArgs nRets 0) false
      (VDec.Lift.symSimdSigOf libcruxHmacMachCFG.symSimdSigs idx).1 0 = true := by decide) :=
  chk_c_of pl libcruxHmacMachCFG libcruxHmacHints H.mcs idx nArgs nRets sn hsn hfit

/-- Postcondition obligation shared across every block continuation. -/
private abbrev PostOk (H : HmacCtx onExit pl ctx) (ab : AllocaId → BitVec 64)
    (post : List Val → SepProp) : Prop :=
  ∀ outPtr : BitVec 64, outPtr ≠ 0#64 → outPtr.toNat % 16 = 0 →
    outPtr.toNat + 32 ≤ USER_VA_LIMIT → outPtr.toNat + 32 ≤ 2 ^ 64 →
    (ptsToU64 H.sretPtr .full 32#64 ∗ ptsToU64 (H.sretPtr + 8#64) .full outPtr ∗
     ptsToU64 (H.sretPtr + 16#64) .full (BitVec.ofNat 64 (hmacTagOutLen H.tagOpt)) ∗
     ptsTo outPtr .full (hmacWith sha256CompressState H.key H.data) ∗ H.block outPtr 32 ∗
     ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
     H.heap (H.physAvail - hmacPhysCost) (H.slotsAvail - hmacSlotsCost) ∗
     ptsToUninit (ab 0) 128) ⊢ post []

private theorem spec_alloc (H : HmacCtx onExit pl ctx) (p s : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc")
      (cCallSpec 2 1 H.mallocStack (rdlAllocSpec H.heap H.block p s H.mallocStack)) :=
  fnSpec_c "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" 2 1 H.mallocStack (H.halloc p s)
private theorem spec_dealloc (H : HmacCtx onExit pl ctx) (ptr : BitVec 64) (req p s : Nat) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc")
      (cCallSpec 3 0 H.freeStack (freeBlockBudgetSpec H.heap H.block ptr req p s H.freeStack)) :=
  fnSpec_c "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" 3 0 H.freeStack (H.hdealloc ptr req p s)
private theorem spec_nblocks (H : HmacCtx onExit pl ctx) (n : Nat) (inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stPtr : BitVec 64) (st : ShaState) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocks")
      (cCallSpec 5 0 224 (haclSha256UpdateNblocksSpec n inPtr dq bs stPtr st)) :=
  fnSpec_c "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl21sha256_update_nblocks" 5 0 224
    (hacl_sha256_update_nblocks_sym_ok (onExit := onExit) n inPtr dq bs stPtr st
      H.hpl.hacl.sym_sha256_update_nblocks
      (Entails.trans H.hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
      (Entails.trans H.hhacl (by unfold HaclSha256LoadedCtx; sep_cancel))
      H.hpl.hacl.ven_nblocks_update)
private theorem spec_update_last (H : HmacCtx onExit pl ctx) (tot rem : Nat) (inPtr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (stPtr : BitVec 64) (st : ShaState) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_last")
      (cCallSpec 6 0 352 (haclSha256UpdateLastSpec tot rem inPtr dq bs stPtr st)) :=
  fnSpec_c "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl18sha256_update_last" 6 0 352
    (hacl_sha256_update_last_sym_ok (onExit := onExit) tot rem inPtr dq bs stPtr st
      H.hpl.hacl H.hhacl H.hmemcpy_code H.hsym_memcpy)

end HmacCtx

/-! ## 3. Shared V2 Continuations (`B43`, `B42`, `B30`, `B29`, `B27`, `B11`) -/

/-- Step a V2 call, unfold callee `AbiSpec` + `regsOfVals`, frame spatial preconditions, and discharge pure obligations. -/
local macro "hmac_call " s:term " with " "[" hs:ident* "]" " by " p:tacticSeq : tactic =>
  `(tactic| (
    wp_call
    dsimp only [$s:term, cCallSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3, gprLocs_4, gprLocs_5, gprLocs_6,
      CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
    iSplitL [$hs*]
    · iSplitL []
      · iPureIntro; ($p:tacticSeq)
      · iFrame))

/-- Step a V2 `loadPairQ 0` at `keyBufPtr + 32#64` (normalizing `(p + 32#64) + 16#64 = p + 48#64`). -/
local macro "hmac_load_k32 " H:ident h2:ident h3:ident : tactic =>
  `(tactic| (
    refine AtomSep.IPM.EnvsEntails.conseq_goal (VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) (dq := .full)
      (AtomSep.Pure.leBytes128_length (word128OfBytesLE (HmacCtx.k0 $H) 32))
      (AtomSep.Pure.leBytes128_length (word128OfBytesLE (HmacCtx.k0 $H) 48))) ?_
    dsimp only [VDec.IR.envGet, VDec.IR.Val.as64, VDec.V2.arm64V2Arch, AtomSep.IPM.IpmLogic.sepConj,
      AtomSep.IPM.IpmLogic.sepImp, AtomSep.IPM.IpmLogic.ptsTo]
    rw [BitVec.add_assoc, show (32#64 : BitVec 64) + 16#64 = 48#64 from rfl]
    iSplitL [$h2]; · iFrame
    iSplitL [$h3]; · iFrame))

/-- Deallocate one 64-byte scratch buffer (`opad`, `ipad`, or `keyBuf`) in `hmac_blk42_epilogue`. -/
local macro "hmac_dealloc64 " H:ident "," hctx:ident "," hheap:ident "," hreg:ident ","
    hlen:ident "," hbuf:ident "," hblk:ident "," ptr:ident "," hnz:ident : tactic =>
  `(tactic| (
    wp_step; wp_step; rw [$hreg:ident]; wp_steps
    iMod (ptsTo_reclaim_len 64 $hlen) with [$hbuf:ident] as $hbuf:ident
    iDestruct (($H).spec_dealloc $ptr 64 ($H).p3 ($H).s3) with [#$hctx:ident] as hc
    hmac_call freeBlockBudgetSpec with [$hbuf:ident $hblk:ident $hheap:ident] by exact ⟨rfl, $hnz⟩
    iIntros $hheap:ident
    iDestruct (Entails.of_eq (by rw [freePhysRefund_64, Nat.add_zero])) with [$hheap:ident] as $hheap:ident))

/-- Allocate one 64-byte scratch buffer (`ipad` or `opad`) in `hmac_blk27_ok` and discharge the OOM branch. -/
local macro "hmac_alloc64 " H:ident "," hctx:ident "," hheap:ident "," hz64:ident ","
    pCur:term "," sCur:term "," pNext:term "," sNext:term ","
    ptr:ident "," hnz:ident "," hbnd:ident "," hbufU:ident "," hblk:ident : tactic =>
  `(tactic| (
    wp_steps; wp_call; wp_steps
    iDestruct (($H).spec_alloc $pCur $sCur) with [#$hctx:ident] as hc
    hmac_call rdlAllocSpec with [$hheap:ident] by
      refine ⟨by decide, max_malloc_ge_64, by decide, by decide, ?_, ?_⟩
      · rw [$hz64:ident]; have := ($H).hphys; dsimp only [hmacPhysCost] at this; omega
      · rw [$hz64:ident]; have := ($H).hslots; dsimp only [hmacSlotsCost] at this; omega
    iIntros $ptr:ident [%hinfo [$hbufU:ident [$hblk:ident $hheap:ident]]]
    rcases hinfo with ⟨$hnz:ident, _, _, $hbnd:ident⟩
    rw [$hz64:ident] at $hbnd:ident
    iDestruct (Entails.of_eq (by
      rw [$hz64:ident,
        show $pCur - mallocPhysCost 64 = $pNext by (try dsimp only [HmacCtx.p3]); omega,
        show $sCur - mallocSlotsCost 64 = $sNext by (try dsimp only [HmacCtx.s3]); omega]))
      with [$hbufU:ident $hblk:ident $hheap:ident] as [$hbufU:ident [$hblk:ident $hheap:ident]]
    wp_steps
    wp_branch hoom
    · exfalso; exact $hnz (beq_iff_eq.mp hoom)))

section Blocks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]

private theorem hmac_blk43_ok (H : HmacCtx onExit pl ctx)
    (ab : AllocaId → BitVec 64) {post tailPost : List Val → SepProp}
    (outPtr : BitVec 64) (hout_nz : outPtr ≠ 0#64) (hout_al : outPtr.toNat % 16 = 0)
    (hout_va : outPtr.toNat + 32 ≤ USER_VA_LIMIT) (hout_bnd : outPtr.toNat + 32 ≤ 2 ^ 64)
    (outerSt : ShaState) (hpost : H.PostOk ab post) :
    (ptsTo (ab 0) .full (hmacWith sha256CompressState H.key H.data) ∗
      (ptsToUninit (ab 0) 32 -∗ ptsToUninit (ab 0) 64) ∗
      ptsTo (ab 0 + 64#64) .full (shaStateBytes outerSt) ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
      ptsToUninit outPtr 32 ∗ H.block outPtr 32 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap (H.physAvail - hmacPhysCost) (H.slotsAvail - hmacSlotsCost)) ⊢
    wpBlock onExit H.cfg libcruxHmacIR ab post 43
      [.i64 outPtr, .i64 H.tagCand, .i64 H.sretPtr] (tailPost := tailPost) := by
  iStart as [htagBuf [hu0_hi [hst [hu96 [houtBuf [hbout [hsret [hkey [hdata hheap]]]]]]]]]
  have htag_len : (hmacWith sha256CompressState H.key H.data).length = 32 :=
    hmacWith_length sha256CompressState H.key H.data
  iDestruct (Entails.of_eq (ptsTo32_eq_2x16 (ab 0) .full htag_len)) with [htagBuf] as [htag0 htag1]
  wp_steps
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [htag0] as hu_t0
  iMod (ptsTo_reclaim_len 16 (AtomSep.Pure.leBytes128_length _)) with [htag1] as hu_t1
  iDestruct (ptsToUninit_merge_entails rfl rfl) with [hu_t0 hu_t1] as hu_t32
  iApplyWand hu0_hi hu_t32 as hu0_64
  iMod (ptsTo_reclaim_len 32 (length_shaStateBytes outerSt)) with [hst] as hu_st
  iDestruct (ptsToUninit_merge_entails (by rw [BitVec.add_assoc]; rfl) rfl) with [hu_st hu96] as hu64_64
  iDestruct (ptsToUninit_merge_entails rfl rfl) with [hu0_64 hu64_64] as hu128
  have hcsel : (if Arm64.ConditionHolds .CC (AtomSep.subPState H.tagCand 32#64) = true then H.tagCand else 32#64) =
      BitVec.ofNat 64 (hmacTagOutLen H.tagOpt) := by
    rw [VDec.IR.conditionHolds_CC_subPState_toNat]; exact tagSel_val H.htag
  wp_jump; wp_steps; wp_ret_raw
  rw [show BitVec.zeroExtend 64 32#32 = 32#64 from rfl, hcsel]
  iApply (hpost outPtr hout_nz hout_al hout_va hout_bnd)
  have hout_eq : ptsTo outPtr .full (hmacWith sha256CompressState H.key H.data) =
      (ptsTo outPtr .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (hmacWith sha256CompressState H.key H.data) 0)) 0)) ∗
       ptsTo (outPtr + 16#64) .full (leBytes128 (word128OfBytesLE (leBytes128 (word128OfBytesLE (hmacWith sha256CompressState H.key H.data) 16)) 0))) := by
    rw [ptsTo32_eq_2x16 outPtr .full htag_len]; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  rw [hout_eq, show (128 : Nat) = 64 + (32 + 32) from rfl]
  unfold ptsToU64; iFrame

private theorem hmac_blk42_epilogue (H : HmacCtx onExit pl ctx)
    (ab : AllocaId → BitVec 64) {post tailPost : List Val → SepProp}
    (P : PadPtrs) (ipadBytes : List (BitVec 8)) (hipad_len : ipadBytes.length = 64)
    (outerSt : ShaState) (hpost : H.PostOk ab post) (env : List Val)
    (h51 : VDec.IR.envGet env 51 = .i64 H.sretPtr) (h52 : VDec.IR.envGet env 52 = .i64 H.tagCand)
    (h53 : VDec.IR.envGet env 53 = .i64 P.k) (h54 : VDec.IR.envGet env 54 = .i64 P.o)
    (h55 : VDec.IR.envGet env 55 = .i64 P.i) :
    (ctx ∗ ptsTo (ab 0) .full (hmacWith sha256CompressState H.key H.data) ∗
      (ptsToUninit (ab 0) 32 -∗ ptsToUninit (ab 0) 64) ∗
      ptsTo (ab 0 + 64#64) .full (shaStateBytes outerSt) ∗ ptsToUninit (ab 0 + 96#64) 32 ∗
      H.PadBufs P ipadBytes ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap H.p3 H.s3) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit H.cfg ab (libcruxHmac_ir_42.ops.drop 58) env
      (fun env' => VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit H.cfg
        (fun b a => wpBlock onExit H.cfg libcruxHmacIR ab post b a (tailPost := tailPost))
        post libcruxHmac_ir_42.term env' libcruxHmacIR.allocas ab tailPost) := by
  have _hchk_alloc := H.chk_c 0 2 1 H.mallocStack H.hmcsMal
  have _hchk_dealloc := H.chk_c 1 3 0 H.freeStack H.hmcsFre
  have _hchk_shim := H.chk_c 3 0 0 0 (Nat.zero_le _)
  have hk0_len := H.hk0_len; have hopad_len := H.hopad_len
  rcases P with ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, _, _⟩
  dsimp only [HmacCtx.PadBufs]
  iStart as [#hctx [htagBuf [hu0_hi [hst [hu96 [[hkbuf [hbk [hipad [hbi [hopad [hbo hsret]]]]]] [hkey [hdata hheap]]]]]]]]
  dsimp only [HmacCtx.cfg, libcruxHmac_ir_42, List.drop]
  iDestruct (shim_fnSpec H.hshim) with [#hctx] as #hc_shim
  -- 8–10. dealloc opad, ipad, keyBuf
  hmac_dealloc64 H, hctx, hheap, h54, hopad_len, hopad, hbo, opadPtr, ho_nz
  hmac_dealloc64 H, hctx, hheap, h55, hipad_len, hipad, hbi, ipadPtr, hi_nz
  hmac_dealloc64 H, hctx, hheap, h53, hk0_len, hkbuf, hbk, keyBufPtr, hk_nz
  -- 11–12. rust_no_alloc_shim + rust_alloc(32, 1)
  have hz32 : (BitVec.zeroExtend 64 32#32).toNat = 32 := rfl
  wp_call; wp_steps
  iDestruct (H.spec_alloc H.p3 H.s3) with [#hctx] as hc
  hmac_call rdlAllocSpec with [hheap] by
    refine ⟨by decide, max_malloc_ge_32, by decide, by decide, ?_, ?_⟩
    · rw [hz32]; have := H.hphys; dsimp only [HmacCtx.p3, hmacPhysCost] at this ⊢; omega
    · rw [hz32]; have := H.hslots; dsimp only [HmacCtx.s3, hmacSlotsCost] at this ⊢; omega
  iIntros outPtr [%hout [houtBuf [hbout hheap]]]
  rcases hout with ⟨hout_nz, hout_al, hout_va, hout_bnd⟩; rw [hz32] at hout_va hout_bnd
  iDestruct (Entails.of_eq (by
    rw [hz32, show H.p3 - mallocPhysCost 32 = H.physAvail - hmacPhysCost by
        have := H.hphys; dsimp only [HmacCtx.p3, hmacPhysCost] at this ⊢; omega,
      show H.s3 - mallocSlotsCost 32 = H.slotsAvail - hmacSlotsCost by
        have := H.hslots; dsimp only [HmacCtx.s3, hmacSlotsCost] at this ⊢; omega]))
    with [houtBuf hbout hheap] as [houtBuf [hbout hheap]]
  wp_branch hoom; · exfalso; exact hout_nz (beq_iff_eq.mp hoom)
  · rw [h52, h51]; iApply (hmac_blk43_ok H ab outPtr hout_nz hout_al hout_va hout_bnd outerSt hpost); iFrame

private theorem hmac_blk42_ok (H : HmacCtx onExit pl ctx)
    (ab : AllocaId → BitVec 64) {post tailPost : List Val → SepProp}
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (P : PadPtrs)
    (totLen remLen : Nat) (remPtr : BitVec 64) (dqRem : Dfrac) (remSlice : List (BitVec 8))
    (st0 : ShaState) (hrem_le : remLen ≤ 64) (hrem_len : remLen ≤ remSlice.length)
    (hrem_bnd : remPtr.toNat + remSlice.length ≤ 2 ^ 64) (hrem_lt64 : remSlice.length < 2 ^ 64)
    (htot_lt64 : totLen < 2 ^ 64)
    (hinner_eq : (haclUpdateLastState sha256CompressState totLen (remSlice.take remLen) st0).toList.flatMap (toBEBytes 4) =
      libcruxHmacInnerPure sha256CompressState H.ipad H.data)
    (hpost : H.PostOk ab post) (useIpad : Bool)
    (huse : useIpad = true → remPtr = P.i ∧ dqRem = .full ∧ remSlice = H.ipad)
    (frame : SepProp)
    (hrestore : ((if useIpad then emp else ptsTo remPtr dqRem remSlice) ∗ frame) ⊢
      ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data) :
    (ctx ∗ ptsToUninit (ab 0) 64 ∗ ptsTo (ab 0 + 64#64) .full (shaStateBytes st0) ∗
      ptsToUninit (ab 0 + 96#64) 32 ∗ H.PadBufs P H.ipad ∗
      (if useIpad then emp else ptsTo remPtr dqRem remSlice) ∗ frame ∗ H.heap H.p3 H.s3) ⊢
    wpBlock onExit H.cfg libcruxHmacIR ab post 42
      [.i64 (BitVec.ofNat 64 totLen), .i64 (BitVec.ofNat 64 remLen), .i64 remPtr,
       .i64 (BitVec.ofNat 64 remSlice.length), .i64 P.i, .i64 P.o,
       .i64 P.k, .i64 H.tagCand, .i64 H.sretPtr]
      (tailPost := tailPost) := by
  have _hchk_alloc := H.chk_c 0 2 1 H.mallocStack H.hmcsMal
  have _hchk_dealloc := H.chk_c 1 3 0 H.freeStack H.hmcsFre
  have _hchk_shim := H.chk_c 3 0 0 0 (Nat.zero_le _)
  have _hchk_init := H.chk_c 4 2 0 16 (le_trans (by decide) H.hmcs480)
  have _hchk_fin := H.chk_c 7 4 0 16 (le_trans (by decide) H.hmcs480)
  have _hchk_last := H.chk_c 10 6 0 352 (le_trans (by decide) H.hmcs480)
  have _hchk_nb := H.chk_c 13 5 0 224 (le_trans (by decide) H.hmcs480)
  have hipad_len := H.hipad_len; have hopad_len := H.hopad_len
  have hab64 := HmacCtx.ab64_bnd hab0
  rcases P with ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
  have hrem_swap : (ptsTo ipadPtr .full H.ipad ∗ (if useIpad then emp else ptsTo remPtr dqRem remSlice)) =
      (ptsTo remPtr dqRem remSlice ∗ (if useIpad then emp else ptsTo ipadPtr .full H.ipad)) := by
    cases useIpad
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact AtomSep.sepConj_comm _ _
    · rcases huse rfl with ⟨rfl, rfl, rfl⟩; rfl
  dsimp only [HmacCtx.PadBufs]
  iStart as [#hctx [hu0 [hst [hu96 [[hkbuf [hbk [hipad [hbi [hopad [hbo hsret]]]]]] [hremOpt [hframe hheap]]]]]]]
  dsimp only [HmacCtx.cfg]
  iDestruct (shim_fnSpec H.hshim) with [#hctx] as #hc_shim
  wp_steps
  -- 1. sha256_update_last (inner)
  iDestruct (Entails.of_eq hrem_swap) with [hipad hremOpt] as [hrem hipadOpt]
  iDestruct (H.spec_update_last totLen remLen remPtr dqRem remSlice (ab 0 + 64#64) st0) with [#hctx] as hc
  hmac_call haclSha256UpdateLastSpec with [hrem hst] by
    refine ⟨by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt htot_lt64, hrem_le, ?_, rfl,
      by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hrem_lt64, hrem_len, hrem_bnd, rfl, by decide, hab64⟩
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat]
  iIntros [hrem hst]
  iDestruct (Entails.of_eq hrem_swap.symm) with [hrem hipadOpt] as [hipad hremOpt]
  wp_steps
  let innerSt := haclUpdateLastState sha256CompressState totLen (remSlice.take remLen) st0
  -- 2. sha256_finish (inner → ipadPtr)
  iDestruct (fnSpec_c "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finish" 4 0 16
    (hacl_sha256_finish_sym_ok (onExit := onExit) (ab 0 + 64#64) .full innerSt ipadPtr H.ipad H.hpl.hacl.sym_sha256_finish H.hcode_fin)) with [#hctx] as hc
  hmac_call haclSha256FinishSpec with [hst hipad] by exact ⟨rfl, by decide, hab64, rfl, by decide, by omega, by omega⟩
  iIntros [hst hipad]
  wp_steps
  let inner := libcruxHmacInnerPure sha256CompressState H.ipad H.data
  have hinner_len : inner.length = 32 := by
    dsimp only [inner]; rw [libcruxHmacInnerPure_eq_sha256With _ _ _ hipad_len, sha256With_length]
  iDestruct (Entails.of_eq (by rw [hinner_eq] : ptsTo ipadPtr .full _ = ptsTo ipadPtr .full (inner ++ H.ipad.drop 32))) with [hipad] as hipad
  -- 3. sha256_init (outer)
  iDestruct (fnSpec_c "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl11sha256_init" 2 0 16
    (hacl_sha256_init_sym_ok (onExit := onExit) (ab 0 + 64#64) (shaStateBytes innerSt) H.hpl.hacl.sym_sha256_init H.hcode_init)) with [#hctx] as hc
  hmac_call haclSha256InitSpec with [hst] by exact ⟨rfl, by decide, length_shaStateBytes innerSt, hab64⟩
  iIntros hst
  wp_steps
  -- 4. sha256_update_nblocks (64, opadPtr)
  iDestruct (H.spec_nblocks 64 opadPtr .full H.opad (ab 0 + 64#64) sha256IV) with [#hctx] as hc
  hmac_call haclSha256UpdateNblocksSpec with [hopad hst] by
    exact ⟨by decide, rfl, rfl, hopad_len.symm, by omega, by omega, by omega, rfl, by decide, hab64⟩
  iIntros [hopad hst]
  iDestruct (Entails.of_eq (by rw [foldl_single_block H.opad hopad_len])) with [hst] as hst
  wp_steps
  -- 5. sha256_update_nblocks (0, ipadPtr)
  iDestruct (H.spec_nblocks 0 ipadPtr .full [] (ab 0 + 64#64) (sha256CompressState sha256IV H.opad)) with [#hctx] as hc
  wp_call
  dsimp only [haclSha256UpdateNblocksSpec, gprLocs_0, gprLocs_1, gprLocs_2, gprLocs_3, gprLocs_4, gprLocs_5, gprLocs_6,
    CallSig.regsOfVals, AtomSep.ABI.V2.RegLoc.write, AtomSep.ABI.V2.AbiVal.as64]
  iSplitL [hst]
  · iSplitL []
    · iPureIntro; exact ⟨by decide, rfl, rfl, rfl, by omega, by decide, by simp; have := ipadPtr.isLt; omega, rfl, by decide, hab64⟩
    · rw [AtomSep.ptsTo_nil]; iFrame
  iIntros [_hnil hst]
  iDestruct (Entails.of_eq (by rw [List.take_nil, chunks64_of_length_lt (by decide), List.foldl_nil])) with [hst] as hst
  wp_steps
  -- 6. sha256_update_last (96, 32, ipadPtr)
  have hcomb_len : (inner ++ H.ipad.drop 32).length = 64 := by
    rw [List.length_append, hinner_len, List.length_drop, hipad_len]
  iDestruct (H.spec_update_last 96 32 ipadPtr .full (inner ++ H.ipad.drop 32) (ab 0 + 64#64) (sha256CompressState sha256IV H.opad)) with [#hctx] as hc
  hmac_call haclSha256UpdateLastSpec with [hipad hst] by
    exact ⟨rfl, by omega, rfl, rfl, hcomb_len.symm, by omega, by omega, rfl, by decide, hab64⟩
  iIntros [hipad hst]
  have htake_inner : (inner ++ H.ipad.drop 32).take 32 = inner := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  iDestruct (Entails.of_eq (by rw [htake_inner])) with [hst] as hst
  wp_steps
  let outerSt := haclUpdateLastState sha256CompressState 96 inner (sha256CompressState sha256IV H.opad)
  -- 7. sha256_finish_uninit (outer → ab 0)
  iFocus hu0 at 0, 32 as [hu0_lo hu0_hi]
  iDestruct (fnSpec_c "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl13sha256_finish" 4 0 16
    (hacl_sha256_finish_uninit_sym_ok (onExit := onExit) (ab 0 + 64#64) .full outerSt (ab 0) H.hpl.hacl.sym_sha256_finish H.hcode_fin)) with [#hctx] as hc
  hmac_call haclSha256FinishUninitSpec with [hst hu0_lo] by exact ⟨rfl, by decide, hab64, rfl, by decide, by omega⟩
  iIntros [hst htagBuf]
  iDestruct (Entails.of_eq (by
    rw [show outerSt.toList.flatMap (toBEBytes 4) = hmacWith sha256CompressState H.key H.data from
      libcruxHmacPure_eq_hmacWith H.key H.data])) with [htagBuf] as htagBuf
  iDestruct (hrestore) with [hremOpt hframe] as [hkey hdata]
  change AtomSep.IPM.EnvsEntails _ _ (VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit H.cfg ab
    (libcruxHmac_ir_42.ops.drop 58) _ _)
  iApply (hmac_blk42_epilogue H ab ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
    (inner ++ H.ipad.drop 32) hcomb_len outerSt hpost _ rfl rfl rfl rfl rfl)
  dsimp only [HmacCtx.PadBufs]; iFrame

private theorem hmac_blk30_ok (H : HmacCtx onExit pl ctx)
    (ab : AllocaId → BitVec 64) {post tailPost : List Val → SepProp}
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (P : PadPtrs)
    (hd_pos : 0 < H.data.length) (hd32 : H.data.length < 2 ^ 32)
    (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64) (hpost : H.PostOk ab post) :
    (ctx ∗ ptsToUninit (ab 0) 64 ∗ ptsTo (ab 0 + 64#64) .full (shaStateBytes sha256IV) ∗
      ptsToUninit (ab 0 + 96#64) 32 ∗ H.PadBufs P H.ipad ∗
      ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗ H.heap H.p3 H.s3) ⊢
    wpBlock onExit H.cfg libcruxHmacIR ab post 30
      [.i64 (BitVec.ofNat 64 H.data.length), .i64 (BitVec.ofNat 64 H.data.length),
       .i64 P.i, .i64 H.dataPtr, .i64 P.o, .i64 P.k, .i64 H.tagCand, .i64 H.sretPtr]
      (tailPost := tailPost) := by
  have _hchk_nb := H.chk_c 13 5 0 224 (le_trans (by decide) H.hmcs480)
  obtain ⟨hw25, hw26, hnblk_lt, hrem_lo, hrem_hi⟩ := hmac_nonempty_nblk_arith hd_pos hd32
  set nblk := 64 * ((H.data.length - 1) / 64)
  let d32 := (BitVec.ofNat 64 H.data.length).truncate 32
  let bitCond := (if (!(AtomSep.subPState (d32 >>> 6) 1#32).c) = true then 0#32 else 0#32 + 1#32) &&&
    (if (!(d32 &&& 0x3f#32 == 0#32)) = true then 0#32 else 0#32 + 1#32)
  set cond := decide (1 ≤ ((BitVec.ofNat 32 H.data.length) >>> 6).toNat) &&
    ((BitVec.ofNat 32 H.data.length &&& 0x3f#32) == 0#32)
  have htrunc : d32 = BitVec.ofNat 32 H.data.length := VDec.IR.truncate32_ofNat64 _
  have hcond_eq : bitCond = if cond then 1#32 else 0#32 := by
    dsimp only [bitCond, cond]; rw [htrunc, VDec.IR.subPState_c_eq_decide, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact (by decide : ∀ b1 b2 : Bool, ((if (!b1) = true then 0#32 else 0#32 + 1#32) &&&
      (if (!b2) = true then 0#32 else 0#32 + 1#32)) = if (b1 && b2) = true then 1#32 else 0#32) _ _
  have hnblk_val : BitVec.zeroExtend 64
      ((if (!(bitCond == 0#32)) = true then d32 >>> 6 - 1#32 else d32 >>> 6) <<< 6) = BitVec.ofNat 64 nblk := by
    rw [hcond_eq, htrunc]
    cases hc : cond <;> simp only [hc, Bool.false_eq_true, ↓reduceIte,
        show (!(1#32 == 0#32)) = true by decide, show (!(0#32 == 0#32)) = false by decide] at hw25 ⊢ <;>
      rw [hw25, VDec.IR.zeroExtend64_ofNat32 (by omega)]
  have hrem_val : BitVec.zeroExtend 64
      (if (!((bitCond &&& 1#32) == 0#32)) = true then d32 - ((d32 >>> 6 - 1#32) <<< 6) else d32 &&& 0x3f#32) =
      BitVec.ofNat 64 (H.data.length - nblk) := by
    rw [hcond_eq, htrunc]
    cases hc : cond <;> simp only [hc, Bool.false_eq_true, ↓reduceIte,
        show (!((1#32 &&& 1#32) == 0#32)) = true by decide, show (!((0#32 &&& 1#32) == 0#32)) = false by decide] at hw26 ⊢ <;>
      rw [hw26, VDec.IR.zeroExtend64_ofNat32 (by omega)]
  have hab64 := HmacCtx.ab64_bnd hab0
  rcases P with ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
  dsimp only [HmacCtx.PadBufs]
  iStart as [#hctx [hu0 [hst [hu96 [[hkbuf [hbk [hipad [hbi [hopad [hbo hsret]]]]]] [hkey [hdata hheap]]]]]]]
  dsimp only [HmacCtx.cfg]
  wp_steps
  wp_branch hlt_data
  · exfalso; erw [hnblk_val] at hlt_data
    dsimp only [Arm64.ConditionHolds] at hlt_data; rw [VDec.IR.subPState_c_eq_decide] at hlt_data
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : H.data.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : nblk < 2 ^ 64)] at hlt_data; omega
  · wp_steps
    -- Call 1: sha256_update_nblocks (64, ipadPtr)
    have hipad_len := H.hipad_len
    iDestruct (H.spec_nblocks 64 ipadPtr .full H.ipad (ab 0 + 64#64) sha256IV) with [#hctx] as hc
    hmac_call haclSha256UpdateNblocksSpec with [hipad hst] by
      exact ⟨by decide, rfl, rfl, hipad_len.symm, by omega, by omega, by omega, rfl, by decide, hab64⟩
    iIntros [hipad hst]
    iDestruct (Entails.of_eq (by rw [foldl_single_block H.ipad H.hipad_len])) with [hst] as hst
    wp_steps
    -- Call 2: sha256_update_nblocks (nblk, dataPtr)
    have hnblk32 : ((if (!(bitCond == 0#32)) = true then d32 >>> 6 - 1#32 else d32 >>> 6) <<< 6) = BitVec.ofNat 32 nblk := by
      simpa [VDec.IR.truncate32_zeroExtend64, VDec.IR.truncate32_ofNat64] using congrArg (BitVec.truncate 32) hnblk_val
    have hdata_split := ptsTo_take_drop_eq H.dataPtr H.dqData H.data (k := nblk) (by omega) (by omega)
    have htake_len : (H.data.take nblk).length = nblk := List.length_take_of_le (by omega)
    iDestruct (Entails.of_eq hdata_split) with [hdata] as [hdataPre hdataRem]
    iDestruct (H.spec_nblocks nblk H.dataPtr H.dqData (H.data.take nblk) (ab 0 + 64#64) (sha256CompressState sha256IV H.ipad)) with [#hctx] as hc
    hmac_call haclSha256UpdateNblocksSpec with [hdataPre hst] by
      refine ⟨by omega, ?_, rfl, ?_, by omega, by omega, by omega, rfl, by decide, hab64⟩
      · erw [hnblk32]; simp
      · erw [hnblk_val]; rw [htake_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    iIntros [hdataPre hst]
    wp_steps
    have hdrop_len : (H.data.drop nblk).length = H.data.length - nblk := List.length_drop
    have hrem_bnd : (H.dataPtr + BitVec.ofNat 64 nblk).toNat + (H.data.drop nblk).length ≤ 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), hdrop_len]; omega
    have hst_nblk : (chunks64 ((H.data.take nblk).take (64 * (nblk / 64)))).foldl sha256CompressState
          (sha256CompressState sha256IV H.ipad) =
        (chunks64 (H.data.take nblk)).foldl sha256CompressState (sha256CompressState sha256IV H.ipad) := by
      rw [show 64 * (nblk / 64) = nblk by omega, List.take_of_length_le (by omega)]
    have htot_eq : BitVec.ofNat 64 nblk + BitVec.ofNat 64 (H.data.length - nblk) + 64#64 = BitVec.ofNat 64 (64 + H.data.length) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have hsub_len : (BitVec.ofNat 64 H.data.length) - BitVec.ofNat 64 nblk = BitVec.ofNat 64 (H.data.drop nblk).length := by
      rw [hdrop_len]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]; simp; omega
    have hinner_ne : (haclUpdateLastState sha256CompressState (64 + H.data.length) ((H.data.drop nblk).take (H.data.length - nblk))
          ((chunks64 (H.data.take nblk)).foldl sha256CompressState (sha256CompressState sha256IV H.ipad))).toList.flatMap (toBEBytes 4) =
        libcruxHmacInnerPure sha256CompressState H.ipad H.data := by
      rw [List.take_of_length_le (by rw [hdrop_len])]; unfold libcruxHmacInnerPure
      cases hdata : H.data with
      | nil => simp [hdata] at hd_pos
      | cons b bs => simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, nblk, hdata]
    iDestruct (Entails.of_eq (by rw [hst_nblk])) with [hst] as hst
    dsimp only [GeneratedLean.VDec.LibcruxHmacDecomp.libcruxHmac_ir_31]
    wp_jump; erw [hnblk_val]
    dsimp only [Arm64.ConditionHolds, AtomSep.logicalPState]
    simp only [VDec.IR.truncate32_zeroExtend64]; erw [hrem_val]
    rw [htot_eq, hsub_len]
    iApply (hmac_blk42_ok H ab hab0 ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
      (64 + H.data.length) (H.data.length - nblk) (H.dataPtr + BitVec.ofNat 64 nblk) H.dqData (H.data.drop nblk)
      ((chunks64 (H.data.take nblk)).foldl sha256CompressState (sha256CompressState sha256IV H.ipad))
      (by omega) (by rw [hdrop_len]) hrem_bnd (by rw [hdrop_len]; omega) (by omega) hinner_ne hpost
      false (by simp) (ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData (H.data.take nblk))
      (by simp only [Bool.false_eq_true, ↓reduceIte]; rw [hdata_split]; sep_perm))
    dsimp only [HmacCtx.PadBufs]; simp only [Bool.false_eq_true, ↓reduceIte]; iFrame

private theorem hmac_blk29_ok (H : HmacCtx onExit pl ctx)
    (ab : AllocaId → BitVec 64) {post tailPost : List Val → SepProp}
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64) (P : PadPtrs)
    (hd32 : H.data.length < 2 ^ 32) (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64)
    (hpost : H.PostOk ab post) :
    let dataNiche := BitVec.ofNat 64 H.data.length <<< 32
    (ctx ∗ ptsToUninit (ab 0) 128 ∗ ptsTo P.k .full H.k0 ∗ H.block P.k 64 ∗
      ptsTo P.i .full H.ipad ∗ H.block P.i 64 ∗ ptsToUninit P.o 64 ∗ H.block P.o 64 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap H.p3 H.s3) ⊢
    wpBlock onExit H.cfg libcruxHmacIR ab post 29
      [.i64 P.k, .i64 P.o, .i64 dataNiche, .i64 P.i,
       .i64 (BitVec.ofNat 64 H.data.length), .i64 H.dataPtr, .i64 H.tagCand, .i64 H.sretPtr]
      (tailPost := tailPost) := by
  intro dataNiche; rcases P with ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
  have hro := Entails.trans H.hhmac (Entails.trans (by unfold LibcruxHmacCtx; sep_cancel)
    (sepConj_mono (roData_cst16 libcrux_hmac_cst16_off80Atom pl) (roData_cst16 libcrux_hmac_cst16_off90Atom pl)))
  have hd_niche_lsr : dataNiche >>> 32 = BitVec.ofNat 64 H.data.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [dataNiche, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; omega
  iStart as [#hctx [hu128 [hkbuf [hbk [hipad [hbi [hopadU [hbo [hsret [hkey [hdata hheap]]]]]]]]]]]
  dsimp only [HmacCtx.cfg]
  iDestruct (hro) with [#hctx] as [#hro80 #hro90]
  iDestruct (Entails.of_eq (ptsTo64_eq_4x16 keyBufPtr .full H.hk0_len)) with [hkbuf] as [hk0 [hk1 [hk2 hk3]]]
  wp_steps; hmac_load_k32 H hk2 hk3; iIntros [hk2 hk3]
  have h24 : libcruxHmacMachCFG.symSigs[24]? = some (.atom libcrux_hmac_cst16_off80Atom.id 0, 0, 0) := rfl
  have h25 : libcruxHmacMachCFG.symSigs[25]? = some (.atom libcrux_hmac_cst16_off90Atom.id 0, 0, 0) := rfl
  wp_steps; rw [h24]; simp only [BitVec.add_zero]; wp_steps; rw [h25]; simp only [BitVec.add_zero]; wp_steps
  have h5c : ∀ s : Fin 16, (0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128 : BitVec 128).extractLsb' (8 * s.val) 8 = 0x5c#8 := by decide
  iDestruct (Entails.of_eq (ptsTo64_eq_4x16 keyBufPtr .full H.hk0_len).symm) with [hk0 hk1 hk2 hk3] as hkbuf
  refine AtomSep.IPM.EnvsEntails.conseq_goal (ipm_cut
    (ptsTo opadPtr .full H.opad ∗ ptsTo (ab 0 + 64#64) .full (shaStateBytes sha256IV) ∗
     ptsToUninit (ab 0) 64 ∗ ptsToUninit (ab 0 + 96#64) 32)) ?_
  iSplitR [hkbuf hbk hipad hbi hbo hsret hkey hdata hheap]
  · rw [show H.opad = H.k0.map (· ^^^ 0x5c#8) from rfl,
        ← ptsTo64_xor_pad opadPtr H.hk0_len 0x5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c5c#128 0x5c#8 h5c,
        ← hmac_cst16_iv_ptsTo (ab 0 + 64#64), BitVec.add_assoc]
    iFrame
  iIntros [hopad [hst [hu0 hu96]]]
  wp_branch hd0
  · -- data.length == 0 → B41 → B42
    have hdata_nil : H.data = [] := by
      have h0 : (BitVec.ofNat 64 H.data.length).toNat = 0 := by rw [← hd_niche_lsr, beq_iff_eq.mp hd0]; rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0
      exact List.eq_nil_of_length_eq_zero h0
    wp_steps
    dsimp only [GeneratedLean.VDec.LibcruxHmacDecomp.libcruxHmac_ir_41]
    wp_jump
    rw [show [Val.i64 (BitVec.zeroExtend 64 64#32), Val.i64 (BitVec.zeroExtend 64 64#32),
          Val.i64 ipadPtr, Val.i64 (BitVec.zeroExtend 64 64#32), Val.i64 ipadPtr,
          Val.i64 opadPtr, Val.i64 keyBufPtr, Val.i64 H.tagCand, Val.i64 H.sretPtr] =
        [Val.i64 (BitVec.ofNat 64 64), Val.i64 (BitVec.ofNat 64 64),
          Val.i64 ipadPtr, Val.i64 (BitVec.ofNat 64 H.ipad.length), Val.i64 ipadPtr,
          Val.i64 opadPtr, Val.i64 keyBufPtr, Val.i64 H.tagCand, Val.i64 H.sretPtr] by
      rw [H.hipad_len]; rfl]
    iApply (hmac_blk42_ok H ab hab0 ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
      64 64 ipadPtr .full H.ipad sha256IV (by omega) (by rw [H.hipad_len]) (by rw [H.hipad_len]; omega)
      (by rw [H.hipad_len]; omega) (by omega)
      (by rw [List.take_of_length_le (by rw [H.hipad_len]), hdata_nil]; rfl)
      hpost true (fun _ => ⟨rfl, rfl, rfl⟩) (ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data)
      (by simp only [↓reduceIte, AtomSep.emp_sepConj]; exact Entails.rfl))
    dsimp only [HmacCtx.PadBufs]; simp only [↓reduceIte]; iFrame
  · -- 0 < data.length → B30
    have hd_pos : 0 < H.data.length := by
      by_contra h0; exact beq_eq_false_iff_ne.mp hd0 (by rw [hd_niche_lsr, show H.data.length = 0 by omega])
    rw [hd_niche_lsr]
    iApply (hmac_blk30_ok H ab hab0 ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
      hd_pos hd32 hd_bnd hpost)
    dsimp only [HmacCtx.PadBufs]; iFrame

private theorem hmac_blk27_ok (H : HmacCtx onExit pl ctx)
    (ab : AllocaId → BitVec 64) {post tailPost : List Val → SepProp}
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hd32 : H.data.length < 2 ^ 32) (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64)
    (keyBufPtr : BitVec 64) (hk_nz : keyBufPtr ≠ 0#64)
    (hpost : H.PostOk ab post) :
    let dataNiche := BitVec.ofNat 64 H.data.length <<< 32
    (ctx ∗
      ptsToUninit (ab 0) 128 ∗
      ptsTo keyBufPtr .full H.k0 ∗ H.block keyBufPtr 64 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap (H.physAvail - mallocPhysCost 64) (H.slotsAvail - mallocSlotsCost 64)) ⊢
    wpBlock onExit H.cfg libcruxHmacIR ab post 27
      [.i64 keyBufPtr, .i64 dataNiche, .i64 (BitVec.ofNat 64 H.data.length), .i64 H.dataPtr, .i64 H.tagCand, .i64 H.sretPtr]
      (tailPost := tailPost) := by
  intro dataNiche
  have _hchk_alloc := H.chk_c 0 2 1 H.mallocStack H.hmcsMal
  have _hchk_shim := H.chk_c 3 0 0 0 (Nat.zero_le _)
  have hz64 : (BitVec.zeroExtend 64 64#32).toNat = 64 := rfl
  iStart as [#hctx [hu128 [hkbuf [hbk [hsret [hkey [hdata hheap]]]]]]]
  dsimp only [HmacCtx.cfg]
  iDestruct (shim_fnSpec H.hshim) with [#hctx] as #hc_shim
  -- B27: alloc ipad (64B)
  hmac_alloc64 H, hctx, hheap, hz64,
    (H.physAvail - mallocPhysCost 64), (H.slotsAvail - mallocSlotsCost 64),
    (H.physAvail - 2 * mallocPhysCost 64), (H.slotsAvail - 2 * mallocSlotsCost 64),
    ipadPtr, hi_nz, hi_bnd, hipadU, hbi
  -- B28: ipad := k₀ XOR 0x36, alloc opad (64B) → B29
  iDestruct (Entails.of_eq (ptsTo64_eq_4x16 keyBufPtr .full H.hk0_len)) with [hkbuf] as [hk0 [hk1 [hk2 hk3]]]
  wp_steps; hmac_load_k32 H hk2 hk3; iIntros [hk2 hk3]
  hmac_alloc64 H, hctx, hheap, hz64,
    (H.physAvail - 2 * mallocPhysCost 64), (H.slotsAvail - 2 * mallocSlotsCost 64),
    H.p3, H.s3, opadPtr, ho_nz, ho_bnd, hopadU, hbo
  have h36 : ∀ s : Fin 16, (0x36363636363636363636363636363636#128 : BitVec 128).extractLsb' (8 * s.val) 8 = 0x36#8 := by decide
  iDestruct (Entails.of_eq (ptsTo64_eq_4x16 keyBufPtr .full H.hk0_len).symm) with [hk0 hk1 hk2 hk3] as hkbuf
  refine AtomSep.IPM.EnvsEntails.conseq_goal (ipm_cut (ptsTo ipadPtr .full H.ipad)) ?_
  iSplitR [hu128 hkbuf hbk hbi hopadU hbo hsret hkey hdata hheap]
  · rw [show H.ipad = H.k0.map (· ^^^ 0x36#8) from rfl,
        ← ptsTo64_xor_pad ipadPtr H.hk0_len 0x36363636363636363636363636363636#128 0x36#8 h36]
    iFrame
  iIntros hipad
  iApply (hmac_blk29_ok H ab hab0 ⟨keyBufPtr, ipadPtr, opadPtr, hk_nz, hi_nz, ho_nz, hi_bnd, ho_bnd⟩
    hd32 hd_bnd hpost)
  iFrame

private theorem hmac_blk11_ok (H : HmacCtx onExit pl ctx)
    (ab : AllocaId → BitVec 64) {post tailPost : List Val → SepProp}
    (hab0 : (ab 0).toNat + 128 ≤ 2 ^ 64)
    (hk32 : H.key.length < 2 ^ 32) (hk_bnd : H.keyPtr.toNat + H.key.length ≤ 2 ^ 64)
    (hd32 : H.data.length < 2 ^ 32) (hd_bnd : H.dataPtr.toNat + H.data.length ≤ 2 ^ 64)
    (keyBufPtr : BitVec 64) (hk_nz : keyBufPtr ≠ 0#64) (hkbuf_bnd : keyBufPtr.toNat + 64 ≤ 2 ^ 64)
    (hpost : H.PostOk ab post) :
    let keyNiche := BitVec.zeroExtend 64 512#32 ||| BitVec.ofNat 64 H.key.length <<< 32
    let dataNiche := BitVec.ofNat 64 H.data.length <<< 32
    (ctx ∗
      ptsToUninit (ab 0) 128 ∗
      ptsTo keyBufPtr .full (List.replicate 64 0#8) ∗ H.block keyBufPtr 64 ∗
      ptsToUninit H.sretPtr 24 ∗ ptsTo H.keyPtr H.dqKey H.key ∗ ptsTo H.dataPtr H.dqData H.data ∗
      H.heap (H.physAvail - mallocPhysCost 64) (H.slotsAvail - mallocSlotsCost 64)) ⊢
    wpBlock onExit H.cfg libcruxHmacIR ab post 11
      [.i64 keyNiche, .i64 keyBufPtr, .i64 H.keyPtr, .i64 (BitVec.ofNat 64 H.key.length),
       .i64 dataNiche, .i64 (BitVec.ofNat 64 H.data.length), .i64 H.dataPtr, .i64 H.tagCand, .i64 H.sretPtr]
      (tailPost := tailPost) := by
  intro keyNiche dataNiche
  have _hchk_h256 := H.chk_c 16 5 0 480 H.hmcs480
  have _hchk_mc := H.chk_c 19 3 1 0 (Nat.zero_le _)
  have hkn_lsr : keyNiche >>> 32 = BitVec.ofNat 64 H.key.length := by
    have h512 : ∀ j < 64, (BitVec.zeroExtend 64 512#32 : BitVec 64).getLsbD j = decide (j = 9) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi; rw [BitVec.getLsbD_ushiftRight]
    by_cases h32 : i < 32
    · rw [BitVec.getLsbD_or, h512 (32 + i) (by omega), show decide (32 + i = 9) = false by simp; omega,
          Bool.false_or, BitVec.getLsbD_shiftLeft]; simp [hi, show 32 + i < 64 by omega, show ¬(32 + i < 32) by omega]
    · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; symm
      simp [BitVec.getLsbD_ofNat,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hk32 (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 32 ≤ i)))]
  have hkey_c (m : Nat) (hm : m < 2 ^ 64) :
      (AtomSep.subPState (keyNiche >>> 32) (BitVec.ofNat 64 m)).c = decide (m ≤ H.key.length) := by
    rw [hkn_lsr, VDec.IR.subPState_c_eq_decide]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : H.key.length < 2 ^ 64), Nat.mod_eq_of_lt hm]
  iStart as [#hctx [hu128 [hkbuf [hbk [hsret [hkey [hdata hheap]]]]]]]
  dsimp only [HmacCtx.cfg]; wp_steps; wp_branch hkey_ge
  · have hk_gt64 : 64 < H.key.length := by
      dsimp only [Arm64.ConditionHolds] at hkey_ge; rw [hkey_c 65 (by decide), decide_eq_true_eq] at hkey_ge; omega
    iDestruct (Entails.of_eq (ptsTo_rep64_split keyBufPtr (by omega : 32 ≤ 64))) with [hkbuf] as [hkLo hkHi]
    wp_steps
    iDestruct (fnSpec_c "_RNvNtCs5as1v7OStEH_12libcrux_sha24hacl8hash_256" 5 0 480
      (hacl_hash_256_sym_ok (onExit := onExit) keyBufPtr (List.replicate 32 0#8) H.keyPtr H.dqKey H.key
        H.hpl.hacl H.hhacl H.hmemcpy_code H.hsym_memcpy)) with [#hctx] as hc
    hmac_call haclHash256Spec with [hkLo hkey] by
      refine ⟨rfl, by decide, by simp, by simp; omega, rfl,
        by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)], hk32, hk_bnd,
        by rw [hkn_lsr]; exact VDec.IR.truncate32_ofNat64 _⟩
    iIntros [hkLo hkey]
    iDestruct (Entails.of_eq (show (ptsTo keyBufPtr .full (sha256With sha256CompressState H.key ++ (List.replicate 32 0#8).drop 32) ∗
        ptsTo (keyBufPtr + 32#64) .full (List.replicate (64 - 32) 0#8)) = ptsTo keyBufPtr .full H.k0 by
      rw [List.drop_of_length_le (by simp), List.append_nil,
          show H.k0 = sha256With sha256CompressState H.key ++ List.replicate 32 0#8 by
            dsimp only [HmacCtx.k0]; rw [libcruxHmacKeyBlock_eq]; simp [hk_gt64, sha256With_length],
          ptsTo_append (by rw [sha256With_length, List.length_replicate]; omega), sha256With_length]))
      with [hkLo hkHi] as hkbuf
    wp_steps; dsimp only [GeneratedLean.VDec.LibcruxHmacDecomp.libcruxHmac_ir_26]; wp_jump
    iApply (hmac_blk27_ok H ab hab0 hd32 hd_bnd keyBufPtr hk_nz hpost); iFrame
  · have hk_le64 : H.key.length ≤ 64 := by
      dsimp only [Arm64.ConditionHolds] at hkey_ge; rw [hkey_c 65 (by decide), decide_eq_false_iff_not] at hkey_ge; omega
    wp_steps; wp_branch hlt_64
    · exfalso; dsimp only [Arm64.ConditionHolds] at hlt_64
      rw [Bool.not_eq_true', hkn_lsr, VDec.IR.subPState_c_eq_decide] at hlt_64; simp at hlt_64
    · iDestruct (Entails.of_eq (ptsTo_rep64_split keyBufPtr hk_le64)) with [hkbuf] as [hkLo hkHi]
      wp_steps
      iDestruct (fnSpec_c "memcpy" 3 1 0
        (AbiCallOk.mono_ctx H.hmemcpy_code (memcpy_sym_ok (onExit := onExit) H.dqKey (List.replicate H.key.length 0#8) H.key H.hsym_memcpy))) with [#hctx] as hc
      hmac_call memcpySpec with [hkLo hkey] by
        rw [hkn_lsr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        exact ⟨List.length_replicate, rfl, by omega, hk_bnd⟩
      iIntros _mcRet [hkLo [hkey _]]
      iDestruct (Entails.of_eq (show (ptsTo keyBufPtr .full H.key ∗
          ptsTo (keyBufPtr + BitVec.ofNat 64 H.key.length) .full (List.replicate (64 - H.key.length) 0#8)) =
          ptsTo keyBufPtr .full H.k0 by
        rw [show H.k0 = H.key ++ List.replicate (64 - H.key.length) 0#8 by
              dsimp only [HmacCtx.k0]; rw [libcruxHmacKeyBlock_eq]; simp [show ¬(64 < H.key.length) by omega],
            ptsTo_append (by simp; omega)])) with [hkLo hkHi] as hkbuf
      wp_steps; dsimp only [GeneratedLean.VDec.LibcruxHmacDecomp.libcruxHmac_ir_13]; wp_jump
      iApply (hmac_blk27_ok H ab hab0 hd32 hd_bnd keyBufPtr hk_nz hpost); iFrame

end Blocks

/-! ## 4. Exported `AbiCallOk` Contracts -/

theorem libcrux_hmac_sha256_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack mallocStack freeStack) := by
  rw [hpl.sym_libcrux_hmac]
  let mcs := Nat.max 480 (Nat.max (Nat.max 48 callocStack) (Nat.max mallocStack freeStack))
  let abi := libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    physAvail slotsAvail callocStack mallocStack freeStack
  let spec := CallSpec.ofAbiSpec (.sret 7 abi.stackNeed .sysv) abi
  have hcode : ctx ⊢ CodeAtomLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans hhmac (by unfold LibcruxHmacCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom pl :=
    Entails.trans (affine_elim ctx) (atomVeneersLoaded_of_noVeneers hpl.no_veneer)
  have hmcs480 : 480 ≤ mcs := Nat.le_max_left _ _
  have hmcsCal : Nat.max 48 callocStack ≤ mcs := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hmcsMal : mallocStack ≤ mcs := le_trans (le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  have hmcsFre : freeStack ≤ mcs := le_trans (le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
  refine liftFn_abiCallOk_decompiled_withMaxCalleeStack
    rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom libcruxHmacMachCFG libcruxHmacHints libcruxHmacIR spec mcs
    hcode hven libcruxHmac_decompiled ?_
    (hstack := by dsimp only [spec, abi, CallSpec.ofAbiSpec, libcruxHmacSha256Spec, hmacStackNeed, libcruxHmacHints, mcs])
    (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (lt_of_lt_of_le (by decide) hmcs480))
    (hchkShape := by dsimp only [spec, CallSpec.ofAbiSpec, CallSig.sret]; decide)
  dsimp only [spec, abi, CallSpec.ofAbiSpec, libcruxHmacSha256Spec]
  v2_start as [#hctx [[%hpre [hsretBuf [hkey [hdata hheap]]]] hu128]]
  change a1.truncate 8 = 0#8 ∧ a2 = keyPtr ∧ a3.toNat = key.length ∧ key.length < 2 ^ 32 ∧
    keyPtr.toNat + key.length ≤ 2 ^ 64 ∧ a4 = dataPtr ∧ a5.toNat = data.length ∧ data.length < 2 ^ 32 ∧
    dataPtr.toNat + data.length ≤ 2 ^ 64 ∧ EncodeTagOpt tagOpt a6 a7 ∧
    a0 = sretPtr ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
    hmacPhysCost ≤ physAvail ∧ hmacSlotsCost ≤ slotsAvail at hpre
  rcases hpre with ⟨ha0, ha1, ha2, hk32, hk_bnd, ha3, ha4, hd32, hd_bnd, htag, hsret, _, _, hphys, hslots⟩
  have hab0 : (allocaBase 0).toNat + 128 ≤ 2 ^ 64 := le_trans (hab 0 128 rfl).2 (by decide)
  subst a0 a2 a4
  have ha3_eq : a3 = BitVec.ofNat 64 key.length :=
    BitVec.eq_of_toNat_eq (by rw [ha2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  have ha5_eq : a5 = BitVec.ofNat 64 data.length :=
    BitVec.eq_of_toNat_eq (by rw [ha4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  subst ha3_eq ha5_eq
  let H : HmacCtx onExit pl ctx :=
    { heap, block, sretPtr, keyPtr, dqKey, key, dataPtr, dqData, data, tagOpt,
      physAvail, slotsAvail, callocStack, mallocStack, freeStack,
      hpl, hhmac, hmemcpy_code, hsym_memcpy, hshim, halloc, hdealloc,
      hphys, hslots, x5 := a6, x6 := a7, htag, mcs, hmcs480, hmcsCal, hmcsMal, hmcsFre }
  have _hchk_shim := H.chk_c 3 0 0 0 (Nat.zero_le _); dsimp only [HmacCtx.cfg, H] at _hchk_shim
  have _hchk_az := H.chk_c 2 2 1 (Nat.max 48 callocStack) hmcsCal; dsimp only [HmacCtx.cfg, H] at _hchk_az
  have hk_hi := bv_lsr32_of_lt32 hk32; have hd_hi := bv_lsr32_of_lt32 hd32
  have halg_zero : (a1.truncate 32 &&& 0xff#32) = 0#32 := by
    have h255 : ∀ i < 32, (0xff#32 : BitVec 32).getLsbD i = decide (i < 8) := by decide
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, h255 i hi, BitVec.getLsbD_zero]
    by_cases h8 : i < 8
    · have := congrArg (·.getLsbD i) ha0; simp [hi, h8] at this ⊢; exact this
    · simp [h8]
  iDestruct (shim_fnSpec hshim) with [#hctx] as #hc_shim
  wp_steps; wp_branch hbr0; swap; · exfalso; exact beq_eq_false_iff_ne.mp hbr0 halg_zero
  wp_steps; wp_branch hbr8; · exfalso; simp [hk_hi] at hbr8
  wp_steps; wp_branch hbr9; · exfalso; simp [hd_hi] at hbr9
  wp_steps; wp_call; wp_steps
  have hz64 : (BitVec.zeroExtend 64 64#32).toNat = 64 := rfl
  iDestruct (fnSpec_c "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" 2 1 (Nat.max 48 callocStack)
    halloc_zeroed) with [#hctx] as hc
  hmac_call rdlAllocZeroedSpec with [hheap] by
    refine ⟨by decide, hmax64, by decide, by decide, ?_, ?_⟩
    · rw [hz64]; dsimp only [hmacPhysCost] at hphys; omega
    · rw [hz64]; dsimp only [hmacSlotsCost] at hslots; omega
  iIntros keyBufPtr [%hk [hkbuf [hbk hheap]]]
  rcases hk with ⟨hk_nz, _, _, hkbuf_bnd⟩; rw [hz64] at hkbuf_bnd
  iDestruct (Entails.of_eq (by rw [hz64])) with [hkbuf hbk hheap] as [hkbuf [hbk hheap]]
  wp_steps; wp_branch hoom_k; · exfalso; exact hk_nz (beq_iff_eq.mp hoom_k)
  have hne0 : Arm64.ConditionHolds .NE (AtomSep.subPState 0#64 0#64) = false := by decide
  have htag_eq_b8 : (if Arm64.ConditionHolds .NE (AtomSep.logicalPState (a6.truncate 32 &&& 1#32)) = true then a7 else BitVec.zeroExtend 64 32#32) =
      H.tagCand := by
    dsimp only [HmacCtx.tagCand, H]; rw [VDec.IR.conditionHolds_NE_logicalPState_decide]
    by_cases h : (a6.truncate 32 &&& 1#32) = 0#32 <;> simp [h]
  let finalPost : List Val → SepProp := fun _ => abi.post {} {} ∗ (ptsToUninit (allocaBase 0) 128 ∗ emp)
  have hpost_final : H.PostOk allocaBase finalPost := by
    intro outPtr h1 h2 h3 h4; dsimp only [finalPost, abi, libcruxHmacSha256Spec, H]
    iStart as [hs0 [hs8 [hs16 [hout [hbout [hk [hd [hh hu]]]]]]]]
    iSplitR [hu]
    · iExists outPtr; iSplitL []
      · iPureIntro; exact ⟨h1, h2, h3, h4⟩
      · iFrame
    · iFrame
  refine AtomSep.IPM.EnvsEntails.conseq_goal (ipm_cut_bupd (ptsToUninit (allocaBase 0) 128)) ?_
  iSplitR [hsretBuf hkey hdata hkbuf hbk hheap]
  · iApply (ptsTo_pair16_uninit_to_128 (allocaBase 0) 0#128 0#128); iFrame
  iIntros hu128
  rw [hk_hi, hd_hi, hne0]; simp only [Bool.false_eq_true, ↓reduceIte]; erw [htag_eq_b8]
  iApply (hmac_blk11_ok (post := finalPost) H allocaBase hab0 hk32 hk_bnd hd32 hd_bnd keyBufPtr hk_nz hkbuf_bnd hpost_final)
  iFrame
theorem libcrux_hmac_sha256_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
    (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
    (maxReq physAvail slotsAvail callocStack mallocStack freeStack : Nat) (hmax64 : 64 ≤ maxReq)
    (hpl : LibcruxHmacPlacement pl) (hhmac : ctx ⊢ LibcruxHmacCtx pl)
    (hmemcpy_code : ctx ⊢ CodeAtomLoaded memcpyAtom pl)
    (hsym_memcpy : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id)
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec)
    (halloc_zeroed : AbiCallOk onExit (pl.symAddr rustAllocZeroedSym) ctx
      (rdlAllocZeroedSpec heap block maxReq physAvail slotsAvail (Nat.max 48 callocStack)))
    (halloc : ∀ p s, AbiCallOk onExit (pl.symAddr rustAllocSym) ctx (rdlAllocSpec heap block p s mallocStack))
    (hdealloc : ∀ ptr req p s, AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockBudgetSpec heap block ptr req p s freeStack)) :
    AbiCallOk onExit (pl.atomAddr rNvCshkD2QSGMpml_12libcrux_hmac4hmacAtom.id) ctx
      (libcruxHmacSha256Spec heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack mallocStack freeStack) := by
  rw [← hpl.sym_libcrux_hmac]
  exact libcrux_hmac_sha256_sym_ok heap block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    maxReq physAvail slotsAvail callocStack mallocStack freeStack hmax64 hpl hhmac
    hmemcpy_code hsym_memcpy hshim halloc_zeroed halloc hdealloc



section RuntimeOk
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (m : MallocngIface onExit pl) (sretPtr keyPtr : BitVec 64) (dqKey : Dfrac) (key : List (BitVec 8))
  (dataPtr : BitVec 64) (dqData : Dfrac) (data : List (BitVec 8)) (tagOpt : Option (BitVec 64))
  (maxReq physAvail slotsAvail callocStack : Nat) (hmax64 : 64 ≤ maxReq)
  (hpl : LibcruxHmacPlacement pl) (hrpl : RuntimePlacement pl)
  (hhmac : ctx ⊢ LibcruxHmacCtx pl) (hrctx : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
  (hcalloc : AbiCallOk onExit (pl.symAddr "calloc") ctx
    (callocNonOomSpec m.Heap m.Block maxReq physAvail slotsAvail callocStack))
include maxReq hmax64 hpl hrpl hhmac hrctx hm hcalloc

theorem libcrux_hmac_sha256_in_runtime_ctx :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256Spec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed) :=
  libcrux_hmac_sha256_sym_ok m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
    maxReq physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed hmax64 hpl hhmac
    (Entails.trans hrctx (by unfold RuntimeLoadedCtx; sep_cancel)) hrpl.sym_memcpy
    (rust_no_alloc_shim_in_runtime_ctx hrpl hrctx)
    (rust_alloc_zeroed_in_runtime_ctx m.Heap m.Block maxReq physAvail slotsAvail callocStack hrpl hrctx hcalloc)
    (fun p s => rust_alloc_in_runtime_ctx m p s hrpl hrctx hm)
    (fun ptr req p s => rust_dealloc_block_in_runtime_ctx m ptr req p s hrpl hrctx hm)

theorem libcrux_hmac_sha256_vec_in_runtime_ctx :
    AbiCallOk onExit (pl.symAddr libcruxHmacSym) ctx
      (libcruxHmacSha256VecSpec m.Heap m.Block sretPtr keyPtr dqKey key dataPtr dqData data tagOpt
        physAvail slotsAvail callocStack m.mallocStackNeed m.freeStackNeed) := by
  have hbase := libcrux_hmac_sha256_in_runtime_ctx m sretPtr keyPtr dqKey key dataPtr dqData data
    tagOpt maxReq physAvail slotsAvail callocStack hmax64 hpl hrpl hhmac hrctx hm hcalloc
  apply AbiCallOk.of_exact_stack; intro rb0 hsp0
  have hok := hbase rb0 (hmacStackNeed callocStack m.mallocStackNeed m.freeStackNeed) hsp0 (Nat.le_refl _)
  apply Reaches.bupd_post
  refine Reaches.conseq (by dsimp only [libcruxHmacSha256VecSpec]; exact Entails.rfl) ?_ hok; intro pc'
  dsimp only [libcruxHmacSha256Spec, libcruxHmacSha256VecSpec]
  have hout_le : hmacTagOutLen tagOpt ≤ 32 := hmacTagOutLen_le_32 tagOpt
  have htag_len : (hmacWith sha256CompressState key data).length = 32 :=
    hmacWith_length sha256CompressState key data
  iStart as [%hpc ⟨%rb', %hcs, hregs, hstk, %outPtr, %hout, hs0, hs8, hs16, htagBuf, hbout, hkey, hdata, hheap⟩]
  iDestruct (Entails.of_eq (ptsTo_take_drop_eq outPtr .full (hmacWith sha256CompressState key data)
    (k := hmacTagOutLen tagOpt) (by omega) (by omega))) with [htagBuf] as [htagPre htagTail]
  iMod (ptsTo_reclaim_len (32 - hmacTagOutLen tagOpt) (by rw [List.length_drop, htag_len]))
    with [htagTail] as htagUninit
  iModIntro; iSplitL []; · iPureIntro; exact hpc
  iExists rb'; iSplitL []; · iPureIntro; exact hcs
  iFrame!; iExists outPtr; iSplitL []; · iPureIntro; exact hout
  iFrame!

end RuntimeOk

end LibsignalBinary.Proofs.Crypto.Hmac.LibcruxHmac
