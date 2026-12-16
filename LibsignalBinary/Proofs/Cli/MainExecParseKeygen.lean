/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.SpecLemmas.SignalSession.RunProofDefs
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.ExtDepsTypes -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainRunKeygenBase -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.ParseConcat2
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecParse4
import LibsignalBinary.Proofs.Cli.MainExecParse7
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2a
import LibsignalBinary.Proofs.Cli.MainExecMain2

/-!
# `mainAtom` `Call::Keygen` `argv` Parsing (`u32::from_str` ≤ 100) & Post-Parse Packing (`Cli.MainExecParseKeygen`)

Proves `argv` parsing and post-parse setup for `libsignal-cli keygen <addr> <n>`:
1. `pack_keygen_callOwn_at_78`: spatial packing of the `56`-byte `Call::Keygen` niche layout
   (`speTagBaseWord`, `CliAddressOwn`, `n : BitVec 32`, `12` B tail) at `spF + 0x78`;
2. `main_parse_keygen_ok`: full `mainAtom + 0x000 .. +0x550` argument collection, `"keygen"`
   match (`+0x1e8`), `libsignal_cli::address`, and inlined `u32::from_str().ok().filter(|n| *n <= 100)`
   (1..8 unrolled digits and `≥ 9` overflow-checked loop), arriving at `+0x550` with `ParsedKeygenAt550`;
3. `main_postparse_keygen_ok`: full `mainAtom + 0x550 .. +0x7ac` post-parse stage (freeing `strVec`,
   skipping `read_stdin` via `x20 > 1`, reading `"coins"`, persisting `CoinsState`, packing
   `CliCallOwn .keygen` at `spF + 0x78` and empty `StoresOwn` at `spF + 0x310`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecParseKeygen

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs Reaches StackBelow CalleeSavedPreserved
  cStringOfBytes emp regsOwn fdCredit fsEntries ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsTo_nil
  pers_dup pure_sepConj_intro_left sepExists_intro
  sepConj_mono sepConj_mono_left sepConj_mono_right sepConj_elim_left sepConj_elim_right
)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom CodeAtomLoaded RODataAtomLoaded
  roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoVerification.LibsignalTripleRatchetRepr (uuidTryParse)
open CryptoVerification.SignalSession (PrintableAsciiArg ArgvFitsInitialStack)
open LibsignalBinary.Proofs.Common.AtomSepHoareBase (UninitSegments listNatSum ptsToUninit_eq_segments)
open LibsignalBinary.Proofs.Protocol.DefsLayout (speTagBaseWord)
open LibsignalBinary.Proofs.Cli.Coins (CoinsGlobalsOwn CoinsState nextGlobalAtom leftGlobalAtom)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (
  parseCliAddress CliAddressOwn CliOptAddressOwn CliCallOwn StoresOwn
)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (
  CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart1 CliMainDataCtxPart2
)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_mainCore)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (
  FILE_CAP IO_STEP_PHYS IO_STEP_SLOTS IO_CALL_PHYS IO_CALL_SLOTS
  RustVecU8Buf readSavedFrame reaches_inspect_regs reaches_bupd_focus
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append
)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.ParseConcat2 (optAllocPhysCost optAllocSlotsCost)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff
)
open LibsignalBinary.Proofs.Cli.MainExecDefs (
  cliAddressAllocLen coinsPathBytes MainCalleeDeps MainSimdPreserved
  mainStackNeed dirHdrBytes empty_storesOwn_of_hdrs
)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (
  printableAsciiArg_bytesOfString argvFitsInitialStack_count_and_len
  remArgvGrowSteps remArgvGrowSteps_four_of_le_four
  CliArgvCstrsOwn cliArgvCstrsOwn_slice_ptsTo
  sliceDescsBytes MainCstrBufOwn MainStrVecOwn mainStrVecOwn_dealloc
)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse4 (main_collect_args_ok)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (
  VecHeapOwn cliAddressOwn_to_words cliAddressOwn_of_words strVec_head_eq step_main_ccmp_1e8
)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (
  pairs_eq_of_len3 cliAddressAllocLen_le optAllocPhysCost_le_io_step optAllocSlotsCost_le_io_step
  split_frame_parse join_frame_60_1056 pair_u64_to_uninit32
)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (rodata_extract)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (
  reaches_perm ofNat_add_one_ne_zero rustVecU8Buf_leak_persist
)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (
  split_1056_coins reaches_forget_coins24 readFileCoinsSpec_frameX16 readFileCoinsSpec_frameX30
  read_file_coins_sym_ok CoinsSretPost ctx_dup ctx_pure_and reaches_add_ro reaches_join_pair
  spF_off_props split_1056_stdin24 reaches_forget_stdin24
)
open LibsignalBinary.Proofs.Cli.MainRunKeygenBase (parseDecimalU32Digits parseU32DecimalBytes)
open LibsignalBinary.Generated.Cli (
  mainAtom
  cst8Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom
  cst16_off70Atom cst16_off80Atom cst16_off90Atom
  lanon_003f00a79e91920624d59726495b7b90_46Atom
  lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom
  lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom
  lanon_003f00a79e91920624d59726495b7b90_53Atom
  lanon_003f00a79e91920624d59726495b7b90_97Atom
)

attribute [local simp]
  readFileCoinsSpec_frameX16 readFileCoinsSpec_frameX30
  freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-- Register and stack invariant at `mainAtom + 0x550` after successfully parsing
`["keygen", addrStr, nStr]` into `(meName, meDev, n)`. -/
@[expose] def ParsedKeygenAt550 (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (rb : MachineRegs)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32) : SepProp :=
  ∃ₛ (nameCap : Nat) (namePtr devWord : BitVec 64),
    ⌜devWord.truncate 8 = meDev ∧ nameCap < 2 ^ 63 ∧
      rb.x21 = n.zeroExtend 64 ∧ rb.x22 = namePtr ∧
      rb.x25 = speTagBaseWord ∧ rb.x28 = 0#64⌝ ∗
    ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 meName.length)) ∗
    ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗
    ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
    VecHeapOwn block nameCap namePtr meName

/-- Register and stack invariant at `mainAtom + 0x5c8` for `Call::Keygen` (with `x20 = 0`, skipping
`read_stdin` and ready to read `"coins"` and pack `CliCallOwn .keygen` at `spF + 0x78`). -/
@[expose] def ParsedKeygenPost5c8 (block : BitVec 64 → Nat → SepProp)
    (spF : BitVec 64) (rb : MachineRegs)
    (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32) : SepProp :=
  ∃ₛ (nameCap : Nat) (namePtr devWord : BitVec 64),
    ⌜devWord.truncate 8 = meDev ∧ nameCap < 2 ^ 63 ∧
      rb.x20 = 0#64 ∧ rb.x21 = n.zeroExtend 64 ∧ rb.x22 = namePtr ∧
      rb.x25 = speTagBaseWord⌝ ∗
    ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 meName.length)) ∗
    ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗
    ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗
    VecHeapOwn block nameCap namePtr meName

/-! ## 1. Pure Decimal `u32` Parsing & `CliCallOwn .keygen` Packing -/

private theorem leBytes64_zext64_u32 (n : BitVec 32) :
    leBytes64 (n.zeroExtend 64) = leBytes32 n ++ [0#8, 0#8, 0#8, 0#8] := by
  have hze : (n.zeroExtend 64).toNat = n.toNat := by bv_omega
  unfold leBytes64 leBytes32 BitVec.extractLsb'; rw [hze]
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le n.isLt (by decide))]

/-- Pure spatial packing lemma converting the concrete words stored at `spF + 0x78 .. +0xb0`
and `VecHeapOwn` into `CliCallOwn block (spF + 0x78#64) .full (.keygen meName meDev n)` (`C16`). -/
theorem pack_keygen_callOwn_at_78 (block : BitVec 64 → Nat → SepProp) (spF : BitVec 64)
    (h56 : (spF + 0x78#64).toNat + 56 ≤ 2 ^ 64)
    {nameCap : Nat} {namePtr devWord x21 x22 x25 x26 w40 w48 w58 : BitVec 64}
    {meName : List (BitVec 8)} {meDev : BitVec 8} {n : BitVec 32}
    (htr : devWord.truncate 8 = meDev)
    (hx21 : x21 = n.zeroExtend 64) (hx22 : x22 = namePtr) (hx25 : x25 = speTagBaseWord)
    (hw40 : w40 = BitVec.ofNat 64 meName.length) (hw48 : w48 = devWord)
    (hw58 : w58 = BitVec.ofNat 64 nameCap) :
    (VecHeapOwn block nameCap namePtr meName ∗
      ptsTo (spF + 0x78#64) .full (leBytes64 x25 ++ leBytes64 w58) ∗
      ptsTo (spF + 0x88#64) .full (leBytes64 x22 ++ leBytes64 w40) ∗
      ptsTo (spF + 0x98#64) .full (leBytes64 w48 ++ leBytes64 x21) ∗
      ptsTo (spF + 0xa8#64) .full (leBytes64 x26)) ⊢
    CliCallOwn block (spF + 0x78#64) .full (.keygen meName meDev n) := by
  rw [← ptsToU64_pair_eq (spF + 0x78#64), ← ptsToU64_pair_eq (spF + 0x88#64), ← ptsToU64_pair_eq (spF + 0x98#64)]
  change VecHeapOwn block nameCap namePtr meName ∗
    (ptsToU64 (spF + 0x78#64) .full x25 ∗ ptsToU64 ((spF + 0x78#64) + 8#64) .full w58) ∗
    (ptsToU64 (spF + 0x88#64) .full x22 ∗ ptsToU64 ((spF + 0x88#64) + 8#64) .full w40) ∗
    (ptsToU64 (spF + 0x98#64) .full w48 ∗ ptsToU64 ((spF + 0x98#64) + 8#64) .full x21) ∗
    ptsToU64 (spF + 0xa8#64) .full x26 ⊢ _
  rw [hx21, hx22, hx25, hw40, hw48, hw58]; unfold CliCallOwn
  refine Entails.trans ?_ (sepExists_intro _ ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 x26))
  refine pure_sepConj_intro_left ⟨h56, rfl⟩ ?_
  have hn_split : (ptsToU64 ((spF + 0x98#64) + 8#64) .full (n.zeroExtend 64) ∗ ptsToU64 (spF + 0xa8#64) .full x26) =
      (ptsToU32 ((spF + 0x78#64) + 40#64) .full n ∗ ptsTo ((spF + 0x78#64) + 44#64) .full ([0#8, 0#8, 0#8, 0#8] ++ leBytes64 x26)) := by
    unfold ptsToU64 ptsToU32
    rw [show (spF + 0x98#64) + 8#64 = (spF + 0x78#64) + 40#64 by bv_omega, leBytes64_zext64_u32 n,
        ptsTo_append (by simp [leBytes32]), show (leBytes32 n).length = 4 from rfl,
        show ((spF + 0x78#64) + 40#64) + BitVec.ofNat 64 4 = (spF + 0x78#64) + 44#64 by bv_omega, AtomSep.sepConj_assoc]
    congr 1; rw [ptsTo_append (by simp [leBytes64]), show ([0#8, 0#8, 0#8, 0#8] : List (BitVec 8)).length = 4 from rfl,
        show ((spF + 0x78#64) + 44#64) + BitVec.ofNat 64 4 = spF + 0xa8#64 by bv_omega]
  rw [show (spF + 0x88#64) + 8#64 = ((spF + 0x78#64) + 8#64) + 16#64 by bv_omega,
      show spF + 0x88#64 = ((spF + 0x78#64) + 8#64) + 8#64 by bv_omega,
      show spF + 0x98#64 = ((spF + 0x78#64) + 8#64) + 24#64 by bv_omega]
  refine Entails.trans (by sep_perm : _ ⊢
    ptsToU64 (spF + 0x78#64) .full speTagBaseWord ∗
    (ptsToU64 ((spF + 0x78#64) + 8#64) .full (BitVec.ofNat 64 nameCap) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 8#64) .full namePtr ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 16#64) .full (BitVec.ofNat 64 meName.length) ∗
      ptsToU64 (((spF + 0x78#64) + 8#64) + 24#64) .full devWord ∗ VecHeapOwn block nameCap namePtr meName) ∗
    (ptsToU64 ((spF + 0x98#64) + 8#64) .full (n.zeroExtend 64) ∗ ptsToU64 (spF + 0xa8#64) .full x26)) ?_
  rw [hn_split]
  exact sepConj_mono Entails.rfl (sepConj_mono (cliAddressOwn_of_words block (by bv_omega) htr) Entails.rfl)

private theorem parseU32DecimalBytes_some {bs : List (BitVec 8)} {n : BitVec 32}
    (h : parseU32DecimalBytes bs = some n) :
    ∃ (b0 : BitVec 8) (rest : List (BitVec 8)) (v : Nat),
      bs = b0 :: rest ∧ (if b0 = 0x2b#8 then rest else b0 :: rest) ≠ [] ∧
      parseDecimalU32Digits 0 (if b0 = 0x2b#8 then rest else b0 :: rest) = some v ∧ v ≤ 100 ∧ n = BitVec.ofNat 32 v := by
  unfold parseU32DecimalBytes at h; split at h
  · cases h
  · cases h
  · rename_i b0 rest _; dsimp only at h
    cases hd_eq : (if b0 = 0x2b#8 then rest else b0 :: rest) with
    | nil => rw [hd_eq] at h; cases h
    | cons d0 ds =>
      rw [hd_eq] at h
      cases hparse : parseDecimalU32Digits 0 (d0 :: ds) with
      | none => rw [hparse] at h; cases h
      | some v =>
        rw [hparse] at h; by_cases hle : v ≤ 100
        · simp only [hle, ↓reduceIte] at h; injection h with hn
          exact ⟨b0, rest, v, rfl, by rw [hd_eq]; simp, by rw [hd_eq]; exact hparse, hle, hn.symm⟩
        · simp only [hle, ↓reduceIte] at h; cases h

private theorem parseDecimalU32Digits_cons {acc : Nat} {b : BitVec 8} {rest : List (BitVec 8)} {v : Nat}
    (h : parseDecimalU32Digits acc (b :: rest) = some v) :
    (b - 0x30#8).toNat ≤ 9 ∧ acc * 10 + (b - 0x30#8).toNat < 2 ^ 32 ∧
    parseDecimalU32Digits (acc * 10 + (b - 0x30#8).toNat) rest = some v := by
  unfold parseDecimalU32Digits at h; dsimp only at h
  by_cases h1 : 9 < (b - 0x30#8).toNat
  · simp only [h1, ↓reduceIte] at h; cases h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : 2 ^ 32 ≤ acc * 10 + (b - 0x30#8).toNat
    · simp only [h2, ↓reduceIte] at h; cases h
    · simp only [h2, ↓reduceIte] at h; exact ⟨by omega, by omega, h⟩

private theorem parseDecimalU32Digits_nil {acc v : Nat} (h : parseDecimalU32Digits acc [] = some v) : acc = v := by
  unfold parseDecimalU32Digits at h; injection h

private theorem zext64_sub48_eq {b : BitVec 8} (hle : (b - 0x30#8).toNat ≤ 9) :
    BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64) = BitVec.ofNat 64 (b - 0x30#8).toNat := by bv_omega

private theorem sub48_not_hi9 {b : BitVec 8} (hle : (b - 0x30#8).toNat ≤ 9) :
    decide (BitVec.truncate 32 9#64 < BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64) = false := decide_eq_false (by bv_omega)

private theorem zext32_sub48_toNat {b : BitVec 8} (hle : (b - 0x30#8).toNat ≤ 9) :
    (BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64) = BitVec.ofNat 32 (b - 0x30#8).toNat := by bv_omega

private theorem madd10_u32_eq {acc d : Nat} (hacc : acc < 2 ^ 32) (hd : d ≤ 9) (hlt : acc * 10 + d < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 d) + BitVec.truncate 32 (BitVec.ofNat 64 acc) * BitVec.truncate 32 10#64) =
      BitVec.ofNat 64 (acc * 10 + d) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 64), Nat.mod_eq_of_lt (by omega : d < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt (by decide : 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by decide : 10 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : acc * 10 + d < 2 ^ 64)]; omega

private theorem umull10_eq {acc : Nat} (hacc : acc < 2 ^ 32) (_h10 : acc * 10 < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 acc)) * BitVec.zeroExtend 64 (BitVec.truncate 32 10#64) =
      BitVec.ofNat 64 (acc * 10) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hacc, Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64)]

private theorem umull10_hi32_zero {acc : Nat} (h10 : acc * 10 < 2 ^ 32) :
    (BitVec.ofNat 64 (acc * 10) &&& 0xffffffff00000000#64) = 0#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
  by_cases h32 : i < 32
  · have hm : ∀ j : Fin 32, (0xffffffff00000000#64).getLsbD j.val = false := by decide
    rw [hm ⟨i, h32⟩, Bool.and_false]
  · rw [BitVec.getLsbD_ofNat, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h10 (Nat.pow_le_pow_right (by decide) (by omega))), Bool.and_false, Bool.false_and]

private theorem adds_u32_eq {acc d : Nat} (hd : d ≤ 9) (h10 : acc * 10 < 2 ^ 32) (hlt : acc * 10 + d < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 d + BitVec.truncate 32 (BitVec.ofNat 64 (acc * 10))) =
      BitVec.ofNat 64 (acc * 10 + d) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (2 ^ 32 : Nat) < 2 ^ 64 := by decide
  rw [Nat.mod_eq_of_lt (by omega : d < 2 ^ 32), Nat.mod_eq_of_lt (by omega : acc * 10 < 2 ^ 64), Nat.mod_eq_of_lt h10,
      Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : d + acc * 10 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : acc * 10 + d < 2 ^ 64)]; omega

private theorem sliceDescsBytes_two (p1 p2 : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    sliceDescsBytes [(p1, bs1), (p2, bs2)] =
      (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ++ (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length)) := by
  simp [sliceDescsBytes, List.append_assoc]

private theorem ubfm_self_ite {α : Type} (a b : α) : (if (BitfieldOp.UBFM == BitfieldOp.UBFM) = true then a else b) = a := rfl
private theorem ubfm_true_ite {α : Type} (a b : α) : (if (BitfieldOp.UBFM == BitfieldOp.UBFM && decide True) = true then a else b) = a := rfl

/-! ## 2. Inlined `u32::from_str` (`≤ 100`) & `mainAtom` Keygen Parsing (`+0x000 .. +0x550`) -/

private def KeygenParseRegs (rb0 r : MachineRegs) (spF cstrBufPtr strBufPtr namePtr : BitVec 64)
    (nameCap strCap pairsLen nameLen : Nat) : Prop :=
  r.sp = spF ∧ r.x1 = BitVec.ofNat 64 nameCap ∧ r.x15 = BitVec.ofNat 64 nameLen ∧
  r.x19 = cstrBufPtr ∧ r.x20 = strBufPtr ∧ r.x22 = namePtr ∧
  r.x23 = BitVec.ofNat 64 strCap ∧ r.x24 = BitVec.ofNat 64 pairsLen ∧
  r.x29 = rb0.sp - 96#64 ∧ MainSimdPreserved rb0 r

private abbrev KeygenParseKont {onExit : ProcessOutcome → Prop} (pl : LinkPlacement) (ctx : SepProp)
    (block : BitVec 64 → Nat → SepProp) (rb0 : MachineRegs) (spF cstrBufPtr strBufPtr : BitVec 64)
    (strCap pairsLen val sRem : Nat) (meName : List (BitVec 8)) (meDev : BitVec 8) (rest : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  ∀ rb550 : MachineRegs, rb550.sp = spF → rb550.x29 = rb0.sp - 96#64 →
    rb550.x19 = cstrBufPtr → rb550.x20 = strBufPtr → rb550.x23 = BitVec.ofNat 64 strCap →
    rb550.x24 = BitVec.ofNat 64 pairsLen → MainSimdPreserved rb0 rb550 →
    Reaches onExit (pl.atomAddr mainAtom.id + 0x550#64)
      (ctx ∗ regsOwn rb550 ∗ StackBelow spF sRem ∗ ParsedKeygenAt550 block spF rb550 meName meDev (BitVec.ofNat 32 val) ∗ rest) post

section KeygenU32

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
variable (block : BitVec 64 → Nat → SepProp)
variable {rb0 : MachineRegs} {spF cstrBufPtr strBufPtr namePtr devWord : BitVec 64}
variable {nameCap strCap pairsLen val sRem : Nat} {meName : List (BitVec 8)} {meDev : BitVec 8}
variable {rest : SepProp} {post : BitVec 64 → SepProp}
variable (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl)
include hcode

set_option maxHeartbeats 400000 in
private theorem step_keygen_u32_fec_to_550 {rb : MachineRegs} (hspF_al : spF.toNat % 16 = 0)
    (hnc63 : nameCap < 2 ^ 63) (hdev_tr : devWord.truncate 8 = meDev) (hval : val ≤ 100)
    (hr : KeygenParseRegs rb0 rb spF cstrBufPtr strBufPtr namePtr nameCap strCap pairsLen meName.length)
    (hx8 : rb.x8 = (BitVec.ofNat 64 val) <<< 32)
    (hk : KeygenParseKont (onExit := onExit) pl ctx block rb0 spF cstrBufPtr strBufPtr strCap pairsLen val sRem meName meDev rest post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0xfec#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF sRem ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ ptsToUninit (spF + 0x58#64) 8 ∗
        VecHeapOwn block nameCap namePtr meName ∗ rest) post := by
  rcases hr with ⟨hsp, hx1, hx15, hx19, hx20, hx22, hx23, hx24, hx29, hsimd⟩
  rw [congrArg regsOwn (show rb = { rb with
      sp := spF, x1 := BitVec.ofNat 64 nameCap, x8 := (BitVec.ofNat 64 val) <<< 32,
      x15 := BitVec.ofNat 64 meName.length, x19 := cstrBufPtr, x20 := strBufPtr, x22 := namePtr,
      x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 } by
    cases rb; dsimp only at hsp hx1 hx8 hx15 hx19 hx20 hx22 hx23 hx24 hx29; rw [hsp, hx1, hx8, hx15, hx19, hx20, hx22, hx23, hx24, hx29])]
  have hlsr : ((BitVec.ofNat 64 val) <<< 32) >>> 32 = BitVec.ofNat 64 val := by bv_omega
  have hge101 : decide (101#64 ≤ BitVec.ofNat 64 val) = false := by simp only [decide_eq_false_iff_not]; bv_omega
  sym_steps 5; sym_branch hbr_ne1
  · exfalso; rw [ubfm_self_ite, hlsr, hge101] at hbr_ne1; revert hbr_ne1; decide
  sym_steps 4; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb550 hrb550 => ?_
  have hx21_550 : rb550.x21 = (BitVec.ofNat 32 val).zeroExtend 64 := by rw [hrb550]; dsimp only; rw [ubfm_self_ite, hlsr]; bv_omega
  refine reaches_ent1 (by unfold ParsedKeygenAt550; refine Entails.trans ?_ (sepExists_intro _ nameCap)
                          refine Entails.trans ?_ (sepExists_intro _ namePtr); refine Entails.trans ?_ (sepExists_intro _ devWord)
                          exact pure_sepConj_intro_left ⟨hdev_tr, hnc63, hx21_550, by rw [hrb550], by rw [hrb550]; rfl, by rw [hrb550]⟩ Entails.rfl :
      (ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 meName.length)) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗ VecHeapOwn block nameCap namePtr meName) ⊢
        ParsedKeygenAt550 block spF rb550 meName meDev (BitVec.ofNat 32 val))
    (by sep_frame; exact Entails.rfl) ?_
  exact reaches_perm (hk rb550 (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]) (by rw [hrb550]; exact hsimd)) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem step_keygen_u32_52c_to_550 {rb : MachineRegs} (hspF_al : spF.toNat % 16 = 0)
    (hnc63 : nameCap < 2 ^ 63) (hdev_tr : devWord.truncate 8 = meDev) (hval : val ≤ 100)
    (hr : KeygenParseRegs rb0 rb spF cstrBufPtr strBufPtr namePtr nameCap strCap pairsLen meName.length)
    (hx9 : rb.x9 = BitVec.ofNat 64 val)
    (hk : KeygenParseKont (onExit := onExit) pl ctx block rb0 spF cstrBufPtr strBufPtr strCap pairsLen val sRem meName meDev rest post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x52c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF sRem ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ ptsToUninit (spF + 0x58#64) 8 ∗
        VecHeapOwn block nameCap namePtr meName ∗ rest) post := by
  rcases hr with ⟨hsp, hx1, hx15, hx19, hx20, hx22, hx23, hx24, hx29, hsimd⟩
  rw [congrArg regsOwn (show rb = { rb with
      sp := spF, x1 := BitVec.ofNat 64 nameCap, x9 := BitVec.ofNat 64 val,
      x15 := BitVec.ofNat 64 meName.length, x19 := cstrBufPtr, x20 := strBufPtr, x22 := namePtr,
      x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 } by
    cases rb; dsimp only at hsp hx1 hx9 hx15 hx19 hx20 hx22 hx23 hx24 hx29; rw [hsp, hx1, hx9, hx15, hx19, hx20, hx22, hx23, hx24, hx29])]
  sym_steps 1; sym_branch hbr_tbz
  · refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbF hrbF => ?_
    exact reaches_perm (step_keygen_u32_fec_to_550 block (rb := rbF) hcode hspF_al hnc63 hdev_tr hval
      ⟨by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF]; exact hsimd⟩
      (by rw [hrbF]; dsimp only; exact ubfm_true_ite _ _) hk) (by sep_perm)
  · exfalso; rw [ubfm_true_ite] at hbr_tbz; simp at hbr_tbz

set_option maxHeartbeats 400000 in
private theorem step_keygen_u32_loop_4f0
    (hk : ∀ rb52c : MachineRegs, KeygenParseRegs rb0 rb52c spF cstrBufPtr strBufPtr namePtr nameCap strCap pairsLen meName.length →
      rb52c.x9 = BitVec.ofNat 64 val → Reaches onExit (pl.atomAddr mainAtom.id + 0x52c#64) (ctx ∗ regsOwn rb52c ∗ StackBelow spF sRem ∗ rest) post) :
    ∀ (rem : List (BitVec 8)) (curPtr : BitVec 64) (acc : Nat) (rb : MachineRegs),
      acc < 2 ^ 32 → rem.length ≤ 16384 → curPtr.toNat + rem.length < 2 ^ 64 → parseDecimalU32Digits acc rem = some val →
      KeygenParseRegs rb0 rb spF cstrBufPtr strBufPtr namePtr nameCap strCap pairsLen meName.length →
      rb.x8 = curPtr → rb.x9 = BitVec.ofNat 64 acc → rb.x10 = BitVec.ofNat 64 rem.length → rb.x12 = 10#64 →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x4f0#64)
        (ctx ∗ regsOwn rb ∗ StackBelow spF sRem ∗ ptsTo curPtr .discarded rem ∗ rest) post := by
  intro rem; induction rem with
  | nil =>
    intro curPtr acc rb _ _ _ hparse ⟨hsp, hx1, hx15, hx19, hx20, hx22, hx23, hx24, hx29, hsimd⟩ _ hx9 hx10 _
    have hEq := parseDecimalU32Digits_nil hparse; subst hEq
    rw [congrArg regsOwn (show rb = { rb with
        sp := spF, x1 := BitVec.ofNat 64 nameCap, x9 := BitVec.ofNat 64 acc, x10 := 0#64, x15 := BitVec.ofNat 64 meName.length,
        x19 := cstrBufPtr, x20 := strBufPtr, x22 := namePtr, x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 } by
      cases rb; simp only [List.length_nil] at hx10; dsimp only at hsp hx1 hx9 hx10 hx15 hx19 hx20 hx22 hx23 hx24 hx29
      rw [hsp, hx1, hx9, hx10, hx15, hx19, hx20, hx22, hx23, hx24, hx29])]
    sym_branch hcbz; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb52c hrb52c => ?_
    exact reaches_perm (hk rb52c ⟨by rw [hrb52c], by rw [hrb52c], by rw [hrb52c], by rw [hrb52c], by rw [hrb52c],
      by rw [hrb52c], by rw [hrb52c], by rw [hrb52c], by rw [hrb52c], by rw [hrb52c]; exact hsimd⟩ (by rw [hrb52c])) (by simp only [ptsTo_nil]; sep_cancel)
  | cons b rest' ih =>
    intro curPtr acc rb hacc hlen hcur_bnd hparse ⟨hsp, hx1, hx15, hx19, hx20, hx22, hx23, hx24, hx29, hsimd⟩ hx8 hx9 hx10 hx12
    obtain ⟨hd_le9, hacc'_lt, hparse'⟩ := parseDecimalU32Digits_cons hparse
    have hrl : rest'.length + 1 ≤ 16384 := by simpa [List.length_cons] using hlen
    have hcb : curPtr.toNat + (rest'.length + 1) < 2 ^ 64 := by simpa [List.length_cons] using hcur_bnd
    have h10_lt : acc * 10 < 2 ^ 32 := by omega
    let d := (b - 0x30#8).toNat
    rw [congrArg regsOwn (show rb = { rb with
        sp := spF, x1 := BitVec.ofNat 64 nameCap, x8 := curPtr, x9 := BitVec.ofNat 64 acc,
        x10 := BitVec.ofNat 64 (b :: rest').length, x12 := 10#64, x15 := BitVec.ofNat 64 meName.length,
        x19 := cstrBufPtr, x20 := strBufPtr, x22 := namePtr, x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 } by
      cases rb; dsimp only at hsp hx1 hx8 hx9 hx10 hx12 hx15 hx19 hx20 hx22 hx23 hx24 hx29
      rw [hsp, hx1, hx8, hx9, hx10, hx12, hx15, hx19, hx20, hx22, hx23, hx24, hx29])]
    rw [show ptsTo curPtr .discarded (b :: rest') = (ptsTo curPtr .discarded [b] ∗ ptsTo (curPtr + 1#64) .discarded rest') by
      change ptsTo curPtr .discarded ([b] ++ rest') = _; rw [ptsTo_append (by simp; omega), List.length_singleton]]
    sym_branch hcbz
    · exfalso
      have htn := congrArg BitVec.toNat (by simpa using hcbz : BitVec.ofNat 64 (b :: rest').length = 0#64)
      simp only [List.length_cons, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rest'.length + 1 < 2 ^ 64),
        show (0#64 : BitVec 64).toNat = 0 from rfl] at htn; omega
    sym_steps 2; sym_branch htst
    · exfalso; simp only [umull10_eq hacc h10_lt, umull10_hi32_zero h10_lt] at htst; revert htst; decide
    sym_steps 6; sym_branch hhi9
    · exfalso; rw [sub48_not_hi9 hd_le9] at hhi9; exact Bool.false_ne_true hhi9
    sym_steps 1
    have hcarry : ((BitVec.zeroExtend 32 b - BitVec.truncate 32 48#64).toNat +
        (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 acc)) * BitVec.zeroExtend 64 (BitVec.truncate 32 10#64))).toNat < 4294967296) := by
      rw [zext32_sub48_toNat hd_le9, umull10_eq hacc h10_lt]; bv_omega
    sym_branch htbz13
    · refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbN hrbN => ?_
      exact reaches_perm (ih (curPtr + 1#64) (acc * 10 + d) rbN hacc'_lt (by omega) (by bv_omega) hparse'
        ⟨by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN], by rw [hrbN]; exact hsimd⟩
        (by rw [hrbN])
        (by rw [hrbN]; dsimp only; rw [zext32_sub48_toNat hd_le9, umull10_eq hacc h10_lt]; exact adds_u32_eq hd_le9 h10_lt hacc'_lt)
        (by rw [hrbN]; dsimp only; simp only [List.length_cons] at hlen ⊢; bv_omega) (by rw [hrbN])) (by sep_cancel)
    · exfalso; rw [decide_eq_true hcarry] at htbz13; revert htbz13; decide

omit [SepPersistent ctx] hcode in
private theorem list_nil_or_cons {α : Type} : ∀ (l : List α), l = [] ∨ ∃ a t, l = a :: t
  | [] => Or.inl rfl
  | a :: t => Or.inr ⟨a, t, rfl⟩

local macro "fast_digit" dPtr:ident "," step_byte:ident "," hdptr_bnd:ident "," hdig_lt9:ident ","
    finish52c:ident "," hsimd:ident ","
    b:ident "," t:ident "," vPrev:ident "," hpPrev:ident "," vCur:ident "," hpCur:ident ","
    off:term "," offNext:term "," nA:num "," nB:num "," bNext:ident "," tNext:ident : tactic =>
  `(tactic| (
    obtain ⟨hd, ha_lt, $hpCur:ident⟩ := parseDecimalU32Digits_cons $hpPrev
    set $vCur:ident := $vPrev * 10 + ($b - 0x30#8).toNat
    rw [$step_byte ($dPtr + $off) $b $t (by have h := $hdptr_bnd; simp only [List.length_cons] at h ⊢; bv_omega),
        show ($dPtr + $off) + 1#64 = $dPtr + $offNext by bv_omega]
    sym_steps $nA; sym_branch hhi
    { exfalso; rw [sub48_not_hi9 hd] at hhi; revert hhi; decide }
    rw [zext64_sub48_eq hd]; sym_steps $nB; rw [madd10_u32_eq (by omega) hd ha_lt]; sym_branch heq
    { refine (list_nil_or_cons $t).elim (fun hnil => ?_) (fun ⟨_, _, hcons⟩ => ?_)
      { subst hnil; have hv := parseDecimalU32Digits_nil $hpCur; subst hv
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => ?_
        exact reaches_perm ($finish52c r ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr],
          by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]; exact $hsimd⟩ (by rw [hr])) (by sep_cancel) }
      { exfalso; subst hcons; have h := $hdig_lt9; simp only [List.length_cons] at heq h; have := beq_iff_eq.mp heq; bv_omega } }
    refine (list_nil_or_cons $t).elim (fun hnil => ?_) (fun ⟨$bNext, $tNext, hcons⟩ => ?_)
    { exfalso; subst hnil; simp at heq }
    subst hcons))

set_option maxHeartbeats 400000 in
private theorem step_keygen_u32_fast_3b4 {rb : MachineRegs} {dPtr : BitVec 64} {digits : List (BitVec 8)}
    (hspF_al : spF.toNat % 16 = 0) (hnc63 : nameCap < 2 ^ 63) (hdev_tr : devWord.truncate 8 = meDev) (hval : val ≤ 100)
    (hdig_ne : digits ≠ []) (hdig_lt9 : digits.length < 9) (hdptr_bnd : dPtr.toNat + digits.length < 2 ^ 64)
    (hparse : parseDecimalU32Digits 0 digits = some val)
    (hr : KeygenParseRegs rb0 rb spF cstrBufPtr strBufPtr namePtr nameCap strCap pairsLen meName.length)
    (hx8 : rb.x8 = dPtr) (hx10 : rb.x10 = BitVec.ofNat 64 digits.length)
    (hk : KeygenParseKont (onExit := onExit) pl ctx block rb0 spF cstrBufPtr strBufPtr strCap pairsLen val sRem meName meDev rest post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x3b4#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF sRem ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ ptsToUninit (spF + 0x58#64) 8 ∗
        VecHeapOwn block nameCap namePtr meName ∗ ptsTo dPtr .discarded digits ∗ rest) post := by
  rcases hr with ⟨hsp, hx1, hx15, hx19, hx20, hx22, hx23, hx24, hx29, hsimd⟩
  rw [congrArg regsOwn (show rb = { rb with
      sp := spF, x1 := BitVec.ofNat 64 nameCap, x8 := dPtr, x10 := BitVec.ofNat 64 digits.length,
      x15 := BitVec.ofNat 64 meName.length, x19 := cstrBufPtr, x20 := strBufPtr, x22 := namePtr,
      x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairsLen, x29 := rb0.sp - 96#64 } by
    cases rb; dsimp only at hsp hx1 hx8 hx10 hx15 hx19 hx20 hx22 hx23 hx24 hx29
    rw [hsp, hx1, hx8, hx10, hx15, hx19, hx20, hx22, hx23, hx24, hx29])]
  have finish52c := fun r hr h9 => step_keygen_u32_52c_to_550 block (rb := r) (namePtr := namePtr) hcode hspF_al hnc63 hdev_tr hval hr h9 hk
  have step_byte : ∀ (p : BitVec 64) (b : BitVec 8) (tl : List (BitVec 8)), p.toNat + (b :: tl).length < 2 ^ 64 →
      ptsTo p .discarded (b :: tl) = (ptsTo p .discarded [b] ∗ ptsTo (p + 1#64) .discarded tl) := fun p b tl hb => by
    simp only [List.length_cons] at hb; change ptsTo p .discarded ([b] ++ tl) = _
    rw [ptsTo_append (by simp; omega), List.length_singleton]
  cases digits with
  | nil => exact absurd rfl hdig_ne
  | cons b0 t0 =>
    obtain ⟨hd0, ha0_lt, hp0⟩ := parseDecimalU32Digits_cons hparse
    rw [show 0 * 10 + (b0 - 0x30#8).toNat = (b0 - 0x30#8).toNat by omega] at ha0_lt hp0
    set v0 := (b0 - 0x30#8).toNat
    rw [step_byte dPtr b0 t0 hdptr_bnd]; sym_branch hcbz
    · exfalso; simp only [List.length_cons] at hcbz hdig_lt9; have := beq_iff_eq.mp hcbz; bv_omega
    sym_steps 3; sym_branch hhi0
    · exfalso; rw [sub48_not_hi9 hd0] at hhi0; revert hhi0; decide
    rw [zext64_sub48_eq hd0]; sym_steps 1; sym_branch heq1
    · cases t0 with
      | nil =>
        have hv0 := parseDecimalU32Digits_nil hp0; subst hv0
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => ?_
        exact reaches_perm (finish52c r ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr],
          by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]; exact hsimd⟩ (by rw [hr])) (by sep_cancel)
      | cons _ _ => exfalso; simp only [List.length_cons] at heq1 hdig_lt9; have := beq_iff_eq.mp heq1; bv_omega
    cases t0 with
    | nil => exfalso; simp at heq1
    | cons b1 t1 =>
      fast_digit dPtr, step_byte, hdptr_bnd, hdig_lt9, finish52c, hsimd, b1, t1, v0, hp0, v1, hp1, 1#64, 2#64, 3, 3, b2, t2
      fast_digit dPtr, step_byte, hdptr_bnd, hdig_lt9, finish52c, hsimd, b2, t2, v1, hp1, v2, hp2, 2#64, 3#64, 3, 2, b3, t3
      fast_digit dPtr, step_byte, hdptr_bnd, hdig_lt9, finish52c, hsimd, b3, t3, v2, hp2, v3, hp3, 3#64, 4#64, 6, 5, b4, t4
      fast_digit dPtr, step_byte, hdptr_bnd, hdig_lt9, finish52c, hsimd, b4, t4, v3, hp3, v4, hp4, 4#64, 5#64, 3, 5, b5, t5
      fast_digit dPtr, step_byte, hdptr_bnd, hdig_lt9, finish52c, hsimd, b5, t5, v4, hp4, v5, hp5, 5#64, 6#64, 3, 5, b6, t6
      fast_digit dPtr, step_byte, hdptr_bnd, hdig_lt9, finish52c, hsimd, b6, t6, v5, hp5, v6, hp6, 6#64, 7#64, 3, 5, b7, t7
      cases t7 with
      | cons _ _ => simp only [List.length_cons] at hdig_lt9; omega
      | nil =>
        obtain ⟨hd7, ha7_lt, hp7⟩ := parseDecimalU32Digits_cons hp6; have hv7 := parseDecimalU32Digits_nil hp7
        sym_steps 3; sym_branch hhi7
        · exfalso; rw [sub48_not_hi9 hd7] at hhi7; revert hhi7; decide
        rw [zext64_sub48_eq hd7]; sym_steps 6; rw [madd10_u32_eq (by omega) hd7 ha7_lt, hv7]; sym_branch htbz7
        · exfalso; rw [ubfm_true_ite] at htbz7; simp at htbz7
        sym_steps 1; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => ?_
        exact reaches_perm (step_keygen_u32_fec_to_550 block (rb := r) hcode hspF_al hnc63 hdev_tr hval
          ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr]; exact hsimd⟩
          (by rw [hr]; dsimp only; exact ubfm_true_ite _ _) hk) (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem step_keygen_u32_39c_to_550 {rb : MachineRegs} {p2 : BitVec 64} {rest2 : List (BitVec 8)} {b0 : BitVec 8}
    (hspF_al : spF.toNat % 16 = 0) (hnc63 : nameCap < 2 ^ 63) (hdev_tr : devWord.truncate 8 = meDev) (hval : val ≤ 100)
    (hlen2 : (b0 :: rest2).length ≤ 16384) (hp2_bnd : p2.toNat + (b0 :: rest2).length < 2 ^ 64)
    (hdig_ne : (if b0 = 0x2b#8 then rest2 else b0 :: rest2) ≠ [])
    (hparse : parseDecimalU32Digits 0 (if b0 = 0x2b#8 then rest2 else b0 :: rest2) = some val)
    (hr : KeygenParseRegs rb0 rb spF cstrBufPtr strBufPtr namePtr nameCap strCap pairsLen meName.length)
    (hx8 : rb.x8 = BitVec.zeroExtend 64 b0) (hx25 : rb.x25 = p2) (hx26 : rb.x26 = BitVec.ofNat 64 (b0 :: rest2).length)
    (hk : KeygenParseKont (onExit := onExit) pl ctx block rb0 spF cstrBufPtr strBufPtr strCap pairsLen val sRem meName meDev rest post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x39c#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF sRem ∗ ptsToUninit (spF + 0x40#64) 8 ∗
        ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ ptsToUninit (spF + 0x58#64) 8 ∗
        VecHeapOwn block nameCap namePtr meName ∗ ptsTo p2 .discarded (b0 :: rest2) ∗ rest) post := by
  rcases hr with ⟨hsp, hx1, hx15, hx19, hx20, hx22, hx23, hx24, hx29, hsimd⟩
  rw [congrArg regsOwn (show rb = { rb with
      sp := spF, x1 := BitVec.ofNat 64 nameCap, x8 := BitVec.zeroExtend 64 b0, x15 := BitVec.ofNat 64 meName.length,
      x19 := cstrBufPtr, x20 := strBufPtr, x22 := namePtr, x23 := BitVec.ofNat 64 strCap,
      x24 := BitVec.ofNat 64 pairsLen, x25 := p2, x26 := BitVec.ofNat 64 (b0 :: rest2).length, x29 := rb0.sp - 96#64 } by
    cases rb; dsimp only at hsp hx1 hx8 hx15 hx19 hx20 hx22 hx23 hx24 hx25 hx26 hx29
    rw [hsp, hx1, hx8, hx15, hx19, hx20, hx22, hx23, hx24, hx25, hx26, hx29])]
  let digits := if b0 = 0x2b#8 then rest2 else b0 :: rest2
  let dPtr := if b0 = 0x2b#8 then p2 + 1#64 else p2
  have hdigits_le : digits.length ≤ 16384 := by dsimp only [digits]; split_ifs <;> (simp only [List.length_cons] at hlen2; omega)
  have hdptr_bnd : dPtr.toNat + digits.length < 2 ^ 64 := by
    dsimp only [digits, dPtr]; split_ifs
    · simp only [List.length_cons] at hp2_bnd; bv_omega
    · exact hp2_bnd
  have hpts_dig : ptsTo p2 .discarded (b0 :: rest2) ⊢ ptsTo dPtr .discarded digits := by
    dsimp only [digits, dPtr]; split_ifs
    · change ptsTo p2 .discarded ([b0] ++ rest2) ⊢ _
      rw [ptsTo_append (by simp only [List.length_singleton]; simp only [List.length_cons] at hp2_bnd; omega), List.length_singleton]
      exact sepConj_elim_right _ _
    · exact Entails.rfl
  have hne_plus : (BitVec.zeroExtend 32 b0 != BitVec.truncate 32 43#64) = !decide (b0 = 0x2b#8) := by
    by_cases h : b0 = 0x2b#8
    · subst h; decide
    · simp only [h, decide_false, Bool.not_false, bne_iff_ne]; intro heq; apply h; bv_omega
  have hx10_eq : BitVec.ofNat 64 (rest2.length + 1) - BitVec.zeroExtend 64 (BitVec.truncate 32
        (if (BitVec.zeroExtend 32 b0 != BitVec.truncate 32 43#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 0#64)
         else BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) + 1#64)) = BitVec.ofNat 64 digits.length := by
    rw [hne_plus]; dsimp only [digits]; by_cases h : b0 = 0x2b#8 <;> simp only [h, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> bv_omega
  have hx8_eq : (if (BitVec.zeroExtend 32 b0 != BitVec.truncate 32 43#64) = true then p2 else p2 + 1#64) = dPtr := by
    rw [hne_plus]; dsimp only [dPtr]; by_cases h : b0 = 0x2b#8 <;> simp [h]
  sym_steps 5; refine reaches_ent1 hpts_dig (by sep_frame; exact Entails.rfl) ?_; sym_branch hhs9
  · sym_steps 2; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbL hrbL => ?_
    exact reaches_perm (step_keygen_u32_loop_4f0 (rb0 := rb0) (spF := spF) (cstrBufPtr := cstrBufPtr) (strBufPtr := strBufPtr)
      (namePtr := namePtr) (nameCap := nameCap) (strCap := strCap) (pairsLen := pairsLen) (val := val) (sRem := sRem) (meName := meName)
      (rest := ptsToUninit (spF + 0x40#64) 8 ∗ ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗ ptsToUninit (spF + 0x58#64) 8 ∗ VecHeapOwn block nameCap namePtr meName ∗ rest)
      hcode (fun rb52c hr52 h9 => reaches_perm (step_keygen_u32_52c_to_550 block (rb := rb52c) hcode hspF_al hnc63 hdev_tr hval hr52 h9 hk) (by sep_perm))
      digits dPtr 0 rbL (by decide) hdigits_le hdptr_bnd hparse
      ⟨by rw [hrbL], by rw [hrbL], by rw [hrbL], by rw [hrbL], by rw [hrbL], by rw [hrbL], by rw [hrbL], by rw [hrbL], by rw [hrbL], by rw [hrbL]; exact hsimd⟩
      (by rw [hrbL]; dsimp only; exact hx8_eq) (by rw [hrbL]; rfl) (by rw [hrbL]; dsimp only; exact hx10_eq) (by rw [hrbL]; rfl)) (by sep_perm)
  · have hlt9 : digits.length < 9 := by rw [← hne_plus, hx10_eq] at hhs9; simp only [decide_eq_false_iff_not] at hhs9; bv_omega
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbF hrbF => ?_
    exact reaches_perm (step_keygen_u32_fast_3b4 block (rb := rbF) (namePtr := namePtr) (digits := digits) hcode hspF_al hnc63 hdev_tr hval
      hdig_ne hlt9 hdptr_bnd hparse
      ⟨by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF], by rw [hrbF]; exact hsimd⟩
      (by rw [hrbF]; dsimp only; exact hx8_eq) (by rw [hrbF]; dsimp only; exact hx10_eq) hk) (by sep_perm)

end KeygenU32

set_option maxHeartbeats 400000 in
/-- Full `mainAtom + 0x000 .. +0x550` argument collection and parsing for `["keygen", addrStr, nStr]`
whenever both `parseCliAddress` and `parseU32DecimalBytes` succeed (`C16`). -/
theorem main_parse_keygen_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 : MachineRegs} {argv0Ptr : BitVec 64}
    (addrStr nStr : String) (meName : List (BitVec 8)) (meDev : BitVec 8) (n : BitVec 32)
    {pairs : List (BitVec 64 × List (BitVec 8))}
    {physAvail slotsAvail : Nat} {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hx0 : rb0.x0 = BitVec.ofNat 64 (pairs.length + 1)) (hx1 : rb0.x1 = argv0Ptr)
    (hpairs_len : pairs.length = 3)
    (h0_bs : (pairs[0]'(by omega)).2 = bytesOfString "keygen")
    (h1_bs : (pairs[1]'(by omega)).2 = bytesOfString addrStr)
    (h2_bs : (pairs[2]'(by omega)).2 = bytesOfString nStr)
    (hascii : ∀ a ∈ ["keygen", addrStr, nStr], PrintableAsciiArg a)
    (hfit : ArgvFitsInitialStack ["keygen", addrStr, nStr])
    (hargv_bnd : (argv0Ptr + 8#64).toNat + 8 * pairs.length ≤ 2 ^ 64)
    (hctx_argv : ctx ⊢ CliArgvCstrsOwn (argv0Ptr + 8#64) pairs)
    (haddr : parseCliAddress uuidTryParse (bytesOfString addrStr) = some (meName, meDev))
    (hn : parseU32DecimalBytes (bytesOfString nStr) = some n)
    (hphys : 4 * IO_STEP_PHYS ≤ physAvail) (hslots : 4 * IO_STEP_SLOTS ≤ slotsAvail)
    (hsome : ∀ (cstrBufPtr strBufPtr : BitVec 64) (strCap pa' sa' : Nat) (rb550 : MachineRegs),
      physAvail - 4 * IO_STEP_PHYS ≤ pa' → slotsAvail - 4 * IO_STEP_SLOTS ≤ sa' →
      rb550.sp = rb0.sp - 1248#64 → rb550.x29 = rb0.sp - 96#64 →
      rb550.x19 = cstrBufPtr → rb550.x20 = strBufPtr →
      rb550.x23 = BitVec.ofNat 64 strCap → rb550.x24 = BitVec.ofNat 64 pairs.length →
      MainSimdPreserved rb0 rb550 →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x550#64)
        (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 64 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
          readSavedFrame rb0 ∗
          ParsedKeygenAt550 m.Block (rb0.sp - 1248#64) rb550 meName meDev n ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa' sa' ∗ rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb')) :
    Reaches onExit (pl.atomAddr mainAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗
        m.Heap physAvail slotsAvail ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hven_1fc := deps.placement.hrm.no_veneers mainAtom.id 0x1fc
  obtain ⟨_, harg_len_le⟩ := argvFitsInitialStack_count_and_len hfit
  have hgrow0 : remArgvGrowSteps pairs.length 4 = 0 := remArgvGrowSteps_four_of_le_four (by omega)
  have hutf8 : ∀ k (hk : k < pairs.length), LibsignalBinary.Proofs.Runtime.Defs.utf8Validate pairs[k].2 = none := fun k hk => by
    have hraw : pairs[k].2 = bytesOfString (["keygen", addrStr, nStr][k]'(by simp; omega)) := by
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> assumption
    rw [hraw]; exact (printableAsciiArg_bytesOfString (hascii _ (List.getElem_mem _))).2.2.2.2
  obtain ⟨_, hspF_al, _, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  have hsret_bnd32 : ((rb0.sp - 1248#64) + 0x1b8#64).toNat + 32 ≤ 2 ^ 64 := by bv_omega
  have haddr_stk : 1200 + m.mallocStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  refine main_collect_args_ok deps hsp0_al hsp0_bnd hx0 hx1 (by omega) hargv_bnd hutf8 hctx_argv (by rw [hgrow0]; omega) (by rw [hgrow0]; omega)
    (fun cstrBufPtr strBufPtr strCap pa1 sa1 rbC hpa1 hsa1 hspC h29C h19C h20C h21C h23C h24C hsimdC => ?_)
  rw [hgrow0] at hpa1 hsa1; simp only [show pairs.length ≠ 2 by omega, ↓reduceIte]
  rw [congrArg regsOwn (show rbC = { rbC with
      sp := rb0.sp - 1248#64, x29 := rb0.sp - 96#64, x19 := cstrBufPtr, x20 := strBufPtr,
      x21 := BitVec.ofNat 64 pairs.length, x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairs.length } by
    cases rbC; dsimp only at hspC h29C h19C h20C h21C h23C h24C; subst hspC h29C h19C h20C h21C h23C h24C; rfl)]
  obtain ⟨⟨p0, bs0⟩, ⟨p1, bs1⟩, ⟨p2, bs2⟩, hp⟩ := pairs_eq_of_len3 hpairs_len
  have hbs0 : bs0 = [0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8] := by rw [show bs0 = bytesOfString "keygen" by simpa [hp] using h0_bs]; decide
  have hbs1 : bs1 = bytesOfString addrStr := by simpa [hp] using h1_bs
  have hbs2 : bs2 = bytesOfString nStr := by simpa [hp] using h2_bs
  have hbs1_le : bs1.length ≤ 16384 := by rw [hbs1]; exact harg_len_le addrStr (by simp)
  have hbs2_le : bs2.length ≤ 16384 := by rw [hbs2]; exact harg_len_le nStr (by simp)
  have hhead := strVec_head_eq m.Block (strCap := strCap) (strBufPtr := strBufPtr) (p0 := p0) (bs0 := bs0) (tl := [(p1, bs1), (p2, bs2)]) (by simp)
  have hslice0 : ctx ⊢ ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗ ptsTo p0 .discarded bs0 := by simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 0) (by omega) hargv_bnd)
  have hslice1 : ctx ⊢ ⌜p1 ≠ 0#64 ∧ 0#8 ∉ bs1 ∧ p1.toNat + bs1.length < 2 ^ 64⌝ ∗ ptsTo p1 .discarded bs1 := by simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 1) (by omega) hargv_bnd)
  have hslice2 : ctx ⊢ ⌜p2 ≠ 0#64 ∧ 0#8 ∉ bs2 ∧ p2.toNat + bs2.length < 2 ^ 64⌝ ∗ ptsTo p2 .discarded bs2 := by simpa [hp] using Entails.trans hctx_argv (cliArgvCstrsOwn_slice_ptsTo (k := 2) (by omega) hargv_bnd)
  have u40 : ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 16 = (ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 8 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8) := by
    rw [AtomSep.ptsToUninit_add (m := 8) (n := 8) (by decide), show ((rb0.sp - 1248#64) + 0x40#64) + 8#64 = (rb0.sp - 1248#64) + 0x48#64 by bv_omega]
  have hsplit6 : ptsTo p0 .discarded [0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8] =
      (ptsTo p0 .discarded [0x6b#8, 0x65#8, 0x79#8, 0x67#8] ∗ ptsTo (p0 + 4#64) .discarded [0x65#8, 0x6e#8]) :=
    ptsTo_append (bs1 := [0x6b#8, 0x65#8, 0x79#8, 0x67#8]) (bs2 := [0x65#8, 0x6e#8]) (by decide)
  rw [hp, hhead, split_frame_parse (rb0.sp - 1248#64), u40]
  refine reaches_inspect_regs fun rbKg hrbKg => ?_
  refine Reaches.mono_pre
    (P' := ⌜4 ≤ strCap ∧ [(p0, bs0), (p1, bs1), (p2, bs2)].length ≤ strCap ∧ strCap ≤ 4096 ∧ strBufPtr ≠ 0#64 ∧ strBufPtr.toNat % 16 = 0 ∧ strBufPtr.toNat + 16 * strCap ≤ 2 ^ 64⌝ ∗
      ⌜p0 ≠ 0#64 ∧ 0#8 ∉ bs0 ∧ p0.toNat + bs0.length < 2 ^ 64⌝ ∗ ⌜p1 ≠ 0#64 ∧ 0#8 ∉ bs1 ∧ p1.toNat + bs1.length < 2 ^ 64⌝ ∗
      ⌜p2 ≠ 0#64 ∧ 0#8 ∉ bs2 ∧ p2.toNat + bs2.length < 2 ^ 64⌝ ∗
      (ctx ∗ regsOwn rbKg ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x40#64) 8 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x48#64) 8 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x58#64) 8 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 32 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1d8#64) 680 ∗
        readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr [(p0, bs0), (p1, bs1), (p2, bs2)] ∗
        ptsToU64 strBufPtr .full p0 ∗ ptsToU64 (strBufPtr + 8#64) .full (BitVec.ofNat 64 bs0.length) ∗
        ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [(p1, bs1), (p2, bs2)]) ∗
        ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, bs0), (p1, bs1), (p2, bs2)].length)) (16 * (strCap - [(p0, bs0), (p1, bs1), (p2, bs2)].length)) ∗
        m.Block strBufPtr (16 * strCap) ∗ m.Heap pa1 sa1 ∗ ptsTo p0 .discarded bs0 ∗ ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2 ∗ rest))
    (by conv_lhs => rw [pers_dup ctx, pers_dup ctx, pers_dup ctx]; simp only [AtomSep.sepConj_assoc]
        refine Entails.trans (sepConj_mono_left _ hslice0) (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono_left _ hslice1))
          (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono_left _ hslice2))) (by sep_perm))))
    (Reaches.pure_left fun hpure_vec => Reaches.pure_left fun ⟨_, _, hp0_bnd⟩ => Reaches.pure_left fun ⟨_, _, hp1_bnd⟩ => Reaches.pure_left fun ⟨_, _, hp2_bnd⟩ => ?_)
  rw [hrbKg]; have hstr_al8 : strBufPtr.toNat % 8 = 0 := by have := hpure_vec.2.2.2.2.1; omega
  have hsl2_split : ptsTo (strBufPtr + 16#64) .full (sliceDescsBytes [(p1, bs1), (p2, bs2)]) =
      (ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)) ∗
        ptsTo (strBufPtr + 32#64) .full (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 bs2.length))) := by
    rw [sliceDescsBytes_two, ptsTo_append (by simp [leBytes64]), show (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 bs1.length)).length = 16 from rfl,
        show (strBufPtr + 16#64) + BitVec.ofNat 64 16 = strBufPtr + 32#64 by bv_omega]
  rw [hbs0, hsplit6, hsl2_split]; unfold ptsToU64
  sym_steps 1; sym_branch hbr_ne3; sym_steps 2; sym_branch hbr_eq4; sym_steps 1; sym_branch hbr_ne6; sym_steps 7
  refine step_main_ccmp_1e8 hcode ?_
  dsimp only [AtomSep.evalCondComparePure, AtomSep.evalAddSubNoCarry, AtomSep.applyOptPState, MachineRegs.setPState,
    MachineRegs.readReg, MachineRegs.readReg64, MachineRegs.readGpr, Arm64.Reg.fromZRBits]
  sym_branch hbr_kg
  · exfalso
    have hcond : (word32OfBytesLE [107#8, 101#8, 121#8, 103#8] 0 == BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 25963#64) &&& 18446744069414649855#64 ||| 1735983104#64)) = true := by decide
    simp only [hcond, ↓reduceIte] at hbr_kg
    change ConditionHolds CondCode.NE (AtomSep.subPState (BitVec.truncate 32 (BitVec.zeroExtend 64 (word16OfBytesLE [101#8, 110#8] 0))) (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 28261#64)))) = true at hbr_kg
    revert hbr_kg; decide
  sym_steps 3
  have had_len_fc : cliAddressAllocLen bs1 ≤ FILE_CAP := Nat.le_trans (cliAddressAllocLen_le bs1) (by dsimp [FILE_CAP]; omega)
  have had_p : optAllocPhysCost (cliAddressAllocLen bs1) ≤ pa1 := Nat.le_trans (optAllocPhysCost_le_io_step had_len_fc) (by omega)
  have had_s : optAllocSlotsCost (cliAddressAllocLen bs1) ≤ sa1 := Nat.le_trans (optAllocSlotsCost_le_io_step _) (by omega)
  have hcode_k : (ctx ∗ ptsTo (p0 + 4#64) .discarded [0x65#8, 0x6e#8] ∗ ptsTo p0 .discarded [0x6b#8, 0x65#8, 0x79#8, 0x67#8] ∗
      ptsTo p1 .discarded bs1 ∗ ptsTo p2 .discarded bs2) ⊢ CodeAtomLoaded mainAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  sym_call (deps.address_ok ((rb0.sp - 1248#64) + 0x1b8#64) p1 .discarded bs1 pa1 sa1)
  have hsimd_ad := mainSimdPreserved_step hsimdC hcs
  let pa2 := pa1 - optAllocPhysCost (cliAddressAllocLen bs1); let sa2 := sa1 - optAllocSlotsCost (cliAddressAllocLen bs1)
  have hpa2_le : physAvail - 4 * IO_STEP_PHYS ≤ pa2 := by have := optAllocPhysCost_le_io_step had_len_fc; dsimp [pa2]; omega
  have hsa2_le : slotsAvail - 4 * IO_STEP_SLOTS ≤ sa2 := by have := optAllocSlotsCost_le_io_step (cliAddressAllocLen bs1); dsimp [sa2]; omega
  rw [hbs1, haddr]; dsimp only [CliOptAddressOwn]
  refine reaches_ent1 (cliAddressOwn_to_words m.Block ((rb0.sp - 1248#64) + 0x1b8#64) meName meDev) (by sep_frame; exact Entails.rfl) ?_
  sym_open_inv as ⟨nameCap, namePtr, devWord, _, hnc63, hdev_tr⟩
  have ha1c0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 8#64 = (rb0.sp - 1248#64) + 0x1c0#64 := by bv_omega
  have ha1c8 : ((rb0.sp - 1248#64) + 0x1b8#64) + 16#64 = ((rb0.sp - 1248#64) + 0x1c0#64) + 8#64 := by bv_omega
  have ha1d0 : ((rb0.sp - 1248#64) + 0x1b8#64) + 24#64 = (rb0.sp - 1248#64) + 0x1d0#64 := by bv_omega
  rw [ha1c0, ha1c8, ha1d0]
  refine reaches_ent1 (Entails.of_eq (ptsToU64_pair_eq ((rb0.sp - 1248#64) + 0x1c0#64) namePtr (BitVec.ofNat 64 meName.length))) (by sep_frame; exact Entails.rfl) ?_
  unfold ptsToU64; sym_steps 2; sym_branch hbr_cmn
  · exfalso; exact ofNat_add_one_ne_zero hnc63 (beq_iff_eq.mp hbr_cmn)
  sym_steps 3
  have hb32 := pair_u64_to_uninit32 ((rb0.sp - 1248#64) + 0x1b8#64) (BitVec.ofNat 64 nameCap) namePtr (BitVec.ofNat 64 meName.length) devWord
  rw [ha1c0, ha1d0] at hb32
  refine reaches_bupd_focus hb32 (by sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨b0, rest2, val, hbs2_eq, hdig_ne, hparse, hval_le, hn_eq⟩ := parseU32DecimalBytes_some (hbs2 ▸ hn); subst hn_eq
  have hrepack_vec : (ptsTo strBufPtr .full (leBytes64 p0) ∗ ptsTo (strBufPtr + 8#64) .full (leBytes64 6#64) ∗
      ptsTo (strBufPtr + 16#64) .full (leBytes64 p1 ++ leBytes64 (BitVec.ofNat 64 (bytesOfString addrStr).length)) ∗
      ptsTo (strBufPtr + 32#64) .full (leBytes64 p2 ++ leBytes64 (BitVec.ofNat 64 (b0 :: rest2).length)) ∗
      ptsToUninit (strBufPtr + BitVec.ofNat 64 (16 * [(p0, [0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8]), (p1, bytesOfString addrStr), (p2, b0 :: rest2)].length))
        (16 * (strCap - [(p0, [0x6b#8, 0x65#8, 0x79#8, 0x67#8, 0x65#8, 0x6e#8]), (p1, bytesOfString addrStr), (p2, b0 :: rest2)].length)) ∗
      m.Block strBufPtr (16 * strCap)) ⊢ MainStrVecOwn m.Block strCap strBufPtr pairs := by
    rw [hp, hhead, eq_true hpure_vec, hbs0, hsl2_split, hbs1, hbs2_eq]; unfold ptsToU64; simp only [AtomSep.pure_true, AtomSep.emp_sepConj]; sep_perm
  have hrepack_60 := (join_frame_60_1056 (rb0.sp - 1248#64)).symm
  have hcont_39c := fun r hr hx8' hx25' hx26' =>
    step_keygen_u32_39c_to_550 m.Block (rb := r) (namePtr := namePtr) (sRem := mainStackRem m rstk) (meName := meName)
      (rest := ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
        MainStrVecOwn m.Block strCap strBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest)
      hcode hspF_al hnc63 hdev_tr hval_le (hbs2_eq ▸ hbs2_le) (hbs2_eq ▸ hp2_bnd) hdig_ne hparse hr hx8' hx25' hx26'
      (fun rb550 s1 s2 s3 s4 s5 s6 s7 => reaches_perm (hsome cstrBufPtr strBufPtr strCap pa2 sa2 rb550 hpa2_le hsa2_le s1 s2 s3 s4 s5 s6 s7) (by sep_perm))
  rw [hbs2_eq] at hbs2_le hp2_bnd ⊢; sym_branch hcbz26
  · exfalso; simp only [List.length_cons] at hbs2_le hcbz26; have := beq_iff_eq.mp hcbz26; bv_omega
  sym_steps 1; sym_branch hne1
  · cases rest2 with
    | nil => exfalso; simp at hne1
    | cons b1 rest3 =>
      have hsplit2 : ptsTo p2 .discarded (b0 :: b1 :: rest3) = (ptsTo p2 .discarded [b0] ∗ ptsTo (p2 + 1#64) .discarded (b1 :: rest3)) := by
        change ptsTo p2 .discarded ([b0] ++ b1 :: rest3) = _; rw [ptsTo_append (by simp only [List.length_cons, List.length_nil] at hp2_bnd ⊢; omega), List.length_singleton]
      rw [hsplit2]; sym_steps 1; refine reaches_ent1 (Entails.of_eq hsplit2.symm) (by sep_frame; exact Entails.rfl) ?_
      refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => reaches_ent1 hrepack_vec (by sep_frame; exact Entails.rfl) ?_
      exact reaches_perm (hcont_39c r ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr, hpairs_len]; rfl, by rw [hr], by rw [hr]; exact hsimd_ad⟩
        (by rw [hr]) (by rw [hr]) (by rw [hr])) (by rw [← hrepack_60, ← hbs0, ← hbs1, ← hbs2_eq, ← hp]; sep_cancel)
  · cases rest2 with
    | cons _ _ => exfalso; simp only [List.length_cons] at hne1 hbs2_le; have := bne_eq_false_iff_eq.mp hne1; bv_omega
    | nil =>
      have hb0_ne_plus : b0 ≠ 0x2b#8 := fun h => by subst h; simp at hdig_ne
      have hd0_le9 : (b0 - 0x30#8).toNat ≤ 9 := by simp only [hb0_ne_plus, ↓reduceIte] at hparse; exact (parseDecimalU32Digits_cons hparse).1
      have hb0_ne_minus : b0 ≠ 0x2d#8 := fun h => by subst h; revert hd0_le9; decide
      sym_steps 3; sym_branch heq_plus
      · exfalso; exact hb0_ne_plus (by have := beq_iff_eq.mp heq_plus; bv_omega)
      sym_steps 1; sym_branch heq_minus
      · exfalso; exact hb0_ne_minus (by have := beq_iff_eq.mp heq_minus; bv_omega)
      sym_steps 1; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun r hr => reaches_ent1 hrepack_vec (by sep_frame; exact Entails.rfl) ?_
      exact reaches_perm (hcont_39c r ⟨by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr], by rw [hr, hpairs_len]; rfl, by rw [hr], by rw [hr]; exact hsimd_ad⟩
        (by rw [hr]) (by rw [hr]) (by rw [hr])) (by rw [← hrepack_60, ← hbs0, ← hbs1, ← hbs2_eq, ← hp]; sep_cancel)

/-! ## 3. Post-Parse `Call::Keygen` Pipeline (`mainAtom + 0x550 .. +0x7ac`) -/

private theorem lsl4_cap {n : Nat} (_hn : n ≤ 4096) : (BitVec.ofNat 64 n) <<< 4 = BitVec.ofNat 64 (16 * n) := by bv_omega

private theorem rodata_cst16 {pl : LinkPlacement} {ctx : SepProp} (atom : ObjDataAtom)
    (hctx : ctx ⊢ RODataAtomLoaded atom pl)
    (hal16 : Nat.max atom.align 1 = 16 := by decide) (hsz16 : atom.size = 16 := by decide)
    (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    (ctx ⊢ ⌜(pl.atomAddr atom.id).toNat % 16 = 0 ∧ (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64⌝) ∧
    (ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) := by
  refine ⟨Entails.trans hctx (Entails.trans (roDataAtomLoaded_bounds atom pl) ?_), Entails.trans hctx (roDataAtomLoaded_noRelocs hnorel hlen)⟩
  rw [hal16, hsz16]; exact AtomSep.pure_elim fun ⟨ha, hb⟩ => AtomSep.pure_intro ⟨ha, by omega⟩

private theorem split_1056_for_678 (spF : BitVec 64) :
    ptsToUninit (spF + 0x60#64) 1056 =
      (ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 16 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        ptsToUninit (spF + 0x98#64) 16 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToUninit (spF + 0xb0#64) 264 ∗
        ptsToUninit (spF + 0x1b8#64) 344 ∗ ptsToUninit (spF + 0x310#64) 320 ∗ ptsToUninit (spF + 0x450#64) 48) := by
  have h := ptsToUninit_eq_segments [24, 16, 16, 16, 8, 264, 344, 320, 48] (spF + 0x60#64) (by decide)
  simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] using h

private theorem split_320_stores_open (spF : BitVec 64) :
    ptsToUninit (spF + 0x310#64) 320 =
      (ptsToUninit (spF + 0x310#64) 8 ∗ ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x328#64) 8 ∗
        ptsToUninit (spF + 0x330#64) 8 ∗ ptsToUninit (spF + 0x338#64) 8 ∗ ptsToUninit (spF + 0x340#64) 8 ∗ ptsToUninit (spF + 0x348#64) 8 ∗
        ptsToUninit (spF + 0x350#64) 8 ∗ ptsToUninit (spF + 0x358#64) 16 ∗ ptsToUninit (spF + 0x368#64) 8 ∗ ptsToUninit (spF + 0x370#64) 8 ∗
        ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x390#64) 8 ∗ ptsToUninit (spF + 0x398#64) 8 ∗
        ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 16 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗ ptsToUninit (spF + 0x3c0#64) 8 ∗
        ptsToUninit (spF + 0x3c8#64) 8 ∗ ptsToUninit (spF + 0x3d0#64) 16 ∗ ptsToUninit (spF + 0x3e0#64) 8 ∗ ptsToUninit (spF + 0x3e8#64) 8 ∗
        ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 16 ∗ ptsToUninit (spF + 0x408#64) 8 ∗ ptsToUninit (spF + 0x410#64) 8 ∗
        ptsToUninit (spF + 0x418#64) 8 ∗ ptsToUninit (spF + 0x420#64) 16 ∗ ptsToUninit (spF + 0x430#64) 8 ∗ ptsToUninit (spF + 0x438#64) 8 ∗
        ptsToUninit (spF + 0x440#64) 8 ∗ ptsToUninit (spF + 0x448#64) 8) := by
  have h := ptsToUninit_eq_segments [8, 8, 8, 8, 8, 8, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 16, 8, 8, 8, 8] (spF + 0x310#64) (by decide)
  simpa only [listNatSum, UninitSegments, BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc] using h

private theorem join_dirHdr40 (p pp : BitVec 64) (plen : Nat) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 8#64) ∗ ptsTo (p + 16#64) .full (leBytes64 0#64) ∗
      ptsTo (p + 24#64) .full (leBytes64 pp) ∗ ptsTo (p + 32#64) .full (leBytes64 (BitVec.ofNat 64 plen))) =
    ptsTo p .full (dirHdrBytes 0 8#64 0 pp plen) := by
  dsimp only [dirHdrBytes]
  rw [ptsTo_append (by simp [leBytes64]), ptsTo_append (by simp [leBytes64]), ptsTo_append (by simp [leBytes64]), ptsTo_append (by simp [leBytes64])]
  simp only [List.length_append, show ∀ w, (leBytes64 w).length = 8 from fun _ => rfl, Nat.reduceAdd, AtomSep.sepConj_assoc]

private theorem split_simd_cst16 (q : BitVec 64) (bs : List (BitVec 8)) (plen : Nat)
    (heq : leBytes128 (word128OfBytesLE bs 0) = leBytes64 (BitVec.ofNat 64 plen) ++ leBytes64 0#64 := by decide) :
    ptsTo q .full (leBytes128 (word128OfBytesLE bs 0)) = (ptsTo q .full (leBytes64 (BitVec.ofNat 64 plen)) ∗ ptsTo (q + 8#64) .full (leBytes64 0#64)) := by
  rw [heq, ← ptsToU64_pair_eq]; rfl

private abbrev Cst16Pure (pl : LinkPlacement) : Prop :=
  ((pl.atomAddr cst16_off40Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off40Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off50Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off50Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off60Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off60Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off70Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off70Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off80Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off80Atom.id).toNat + 16 ≤ 2 ^ 64) ∧
  ((pl.atomAddr cst16_off90Atom.id).toNat % 16 = 0 ∧ (pl.atomAddr cst16_off90Atom.id).toNat + 16 ≤ 2 ^ 64)

private abbrev Cst16Ro (pl : LinkPlacement) : SepProp :=
  ptsTo (pl.atomAddr cst16_off40Atom.id) .discarded cst16_off40Atom.bytes ∗ ptsTo (pl.atomAddr cst16_off50Atom.id) .discarded cst16_off50Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off60Atom.id) .discarded cst16_off60Atom.bytes ∗ ptsTo (pl.atomAddr cst16_off70Atom.id) .discarded cst16_off70Atom.bytes ∗
  ptsTo (pl.atomAddr cst16_off80Atom.id) .discarded cst16_off80Atom.bytes ∗ ptsTo (pl.atomAddr cst16_off90Atom.id) .discarded cst16_off90Atom.bytes

private theorem rodata_cst16_all {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hrm : ctx ⊢ CliMainCoreLoadedCtx pl) :
    (ctx ⊢ ⌜Cst16Pure pl⌝) ∧ (ctx ⊢ Cst16Ro pl) := by
  have hmd1 : ctx ⊢ CliMainDataCtxPart1 pl := Entails.trans hrm (by unfold CliMainCoreLoadedCtx CliMainDataCtx; sep_cancel)
  have hc40 := rodata_cst16 cst16_off40Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc50 := rodata_cst16 cst16_off50Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc60 := rodata_cst16 cst16_off60Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc70 := rodata_cst16 cst16_off70Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc80 := rodata_cst16 cst16_off80Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  have hc90 := rodata_cst16 cst16_off90Atom (Entails.trans hmd1 (by unfold CliMainDataCtxPart1; sep_cancel))
  exact ⟨ctx_pure_and hc40.1 (ctx_pure_and hc50.1 (ctx_pure_and hc60.1 (ctx_pure_and hc70.1 (ctx_pure_and hc80.1 hc90.1)))),
    ctx_dup hc40.2 (ctx_dup hc50.2 (ctx_dup hc60.2 (ctx_dup hc70.2 (ctx_dup hc80.2 hc90.2))))⟩

set_option maxHeartbeats 400000 in
private theorem pack_empty_stores_at_310 (pl : LinkPlacement) (block : BitVec 64 → Nat → SepProp)
    {spF : BitVec 64} (hst320 : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64) :
    (ptsTo (spF + 0x310#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x318#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x320#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x328#64) .full (leBytes64 1#64) ∗
      ptsTo (spF + 0x330#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x338#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x340#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x348#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x350#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id)) ∗ ptsTo ((spF + 0x310#64) + 0x48#64) .full (leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0)) ∗
      ptsTo (spF + 0x368#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x370#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x378#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)) ∗ ptsTo (spF + 0x380#64) .full (leBytes128 (word128OfBytesLE cst16_off50Atom.bytes 0)) ∗
      ptsTo (spF + 0x390#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x398#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x3a0#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)) ∗ ptsTo ((spF + 0x310#64) + 0x98#64) .full (leBytes128 (word128OfBytesLE cst16_off60Atom.bytes 0)) ∗
      ptsTo (spF + 0x3b8#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x3c0#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x3c8#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)) ∗ ptsTo (spF + 0x3d0#64) .full (leBytes128 (word128OfBytesLE cst16_off70Atom.bytes 0)) ∗
      ptsTo (spF + 0x3e0#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x3e8#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x3f0#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id)) ∗ ptsTo ((spF + 0x310#64) + 0xe8#64) .full (leBytes128 (word128OfBytesLE cst16_off80Atom.bytes 0)) ∗
      ptsTo (spF + 0x408#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x410#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x418#64) .full (leBytes64 (pl.atomAddr cst8Atom.id)) ∗ ptsTo (spF + 0x420#64) .full (leBytes128 (word128OfBytesLE cst16_off90Atom.bytes 0)) ∗
      ptsTo (spF + 0x430#64) .full (leBytes64 8#64) ∗ ptsTo (spF + 0x438#64) .full (leBytes64 0#64) ∗ ptsTo (spF + 0x440#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id)) ∗ ptsTo (spF + 0x448#64) .full (leBytes64 6#64)) ⊢ StoresOwn pl block (spF + 0x310#64) .full {} := by
  have hd : ∀ (off p8 p16 p24 p32 pp : BitVec 64) (plen : Nat) (R : SepProp),
      (spF + off) + 8#64 = spF + p8 → (spF + off) + 16#64 = spF + p16 → (spF + off) + 24#64 = spF + p24 → (spF + off) + 32#64 = spF + p32 →
      (ptsTo (spF + off) .full (leBytes64 0#64) ∗ ptsTo (spF + p8) .full (leBytes64 8#64) ∗ ptsTo (spF + p16) .full (leBytes64 0#64) ∗ ptsTo (spF + p24) .full (leBytes64 pp) ∗ ptsTo (spF + p32) .full (leBytes64 (BitVec.ofNat 64 plen)) ∗ R) =
      (ptsTo (spF + off) .full (dirHdrBytes 0 8#64 0 pp plen) ∗ R) := fun _ _ _ _ _ _ _ _ h8 h16 h24 h32 => by
    rw [← h8, ← h16, ← h24, ← h32, ← join_dirHdr40]; simp only [AtomSep.sepConj_assoc]
  rw [split_simd_cst16 ((spF + 0x310#64) + 0x48#64) cst16_off40Atom.bytes 10, split_simd_cst16 (spF + 0x380#64) cst16_off50Atom.bytes 15,
      split_simd_cst16 ((spF + 0x310#64) + 0x98#64) cst16_off60Atom.bytes 23, split_simd_cst16 (spF + 0x3d0#64) cst16_off70Atom.bytes 26,
      split_simd_cst16 ((spF + 0x310#64) + 0xe8#64) cst16_off80Atom.bytes 17, split_simd_cst16 (spF + 0x420#64) cst16_off90Atom.bytes 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, AtomSep.sepConj_assoc]
  rw [hd 0x310#64 0x318#64 0x320#64 0x328#64 0x330#64 _ 0 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x338#64 0x340#64 0x348#64 0x350#64 0x358#64 _ 10 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x360#64 0x368#64 0x370#64 0x378#64 0x380#64 _ 15 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x388#64 0x390#64 0x398#64 0x3a0#64 0x3a8#64 _ 23 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x3b0#64 0x3b8#64 0x3c0#64 0x3c8#64 0x3d0#64 _ 26 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x3d8#64 0x3e0#64 0x3e8#64 0x3f0#64 0x3f8#64 _ 17 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      hd 0x400#64 0x408#64 0x410#64 0x418#64 0x420#64 _ 8 _ (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega),
      show spF + 0x430#64 = (spF + 0x428#64) + 8#64 by bv_omega, show spF + 0x438#64 = (spF + 0x428#64) + 16#64 by bv_omega,
      show spF + 0x440#64 = (spF + 0x428#64) + 24#64 by bv_omega, show spF + 0x448#64 = (spF + 0x428#64) + 32#64 by bv_omega,
      join_dirHdr40 (spF + 0x428#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6,
      show spF + 0x338#64 = (spF + 0x310#64) + 40#64 by bv_omega, show spF + 0x360#64 = (spF + 0x310#64) + 80#64 by bv_omega,
      show spF + 0x388#64 = (spF + 0x310#64) + 120#64 by bv_omega, show spF + 0x3b0#64 = (spF + 0x310#64) + 160#64 by bv_omega,
      show spF + 0x3d8#64 = (spF + 0x310#64) + 200#64 by bv_omega, show spF + 0x400#64 = (spF + 0x310#64) + 240#64 by bv_omega,
      show spF + 0x428#64 = (spF + 0x310#64) + 280#64 by bv_omega]
  exact empty_storesOwn_of_hdrs pl block hst320

private def StoresPartBUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x310#64) 8 ∗ ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x330#64) 8 ∗ ptsToUninit (spF + 0x338#64) 8 ∗
  ptsToUninit (spF + 0x340#64) 8 ∗ ptsToUninit (spF + 0x348#64) 8 ∗ ptsToUninit (spF + 0x368#64) 8 ∗ ptsToUninit (spF + 0x370#64) 8 ∗
  ptsToUninit (spF + 0x390#64) 8 ∗ ptsToUninit (spF + 0x398#64) 8 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗ ptsToUninit (spF + 0x3c0#64) 8 ∗
  ptsToUninit (spF + 0x3e0#64) 8 ∗ ptsToUninit (spF + 0x3e8#64) 8 ∗ ptsToUninit (spF + 0x408#64) 8 ∗ ptsToUninit (spF + 0x410#64) 8 ∗
  ptsToUninit (spF + 0x418#64) 8 ∗ ptsToUninit (spF + 0x420#64) 16 ∗ ptsToUninit (spF + 0x430#64) 8 ∗ ptsToUninit (spF + 0x438#64) 8 ∗
  ptsToUninit (spF + 0x440#64) 8 ∗ ptsToUninit (spF + 0x448#64) 8

set_option maxHeartbeats 400000 in
private theorem step_740_to_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {sRem : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl) (hspF_al : spF.toNat % 16 = 0)
    (hst320 : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64)
    (hs : rb.sp = spF) (h8 : rb.x8 = 8#64) (hv0 : rb.simd.v0 = word128OfBytesLE cst16_off90Atom.bytes 0) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb7ac : MachineRegs, rb7ac.sp = spF → rb7ac.x0 = rb.x0 → rb7ac.x1 = rb.x1 → rb7ac.x2 = rb.x2 →
      rb7ac.x3 = rb.x3 → rb7ac.x4 = rb.x4 → rb7ac.x19 = rb.x19 → rb7ac.x20 = rb.x20 → rb7ac.x22 = rb.x22 →
      rb7ac.x23 = rb.x23 → rb7ac.x24 = rb.x24 → rb7ac.x29 = rb.x29 → MainSimdPreserved rb0 rb7ac →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x7ac#64)
        (ctx ∗ regsOwn rb7ac ∗ StackBelow spF sRem ∗ StoresOwn pl block (spF + 0x310#64) .full {} ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x740#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF sRem ∗ ptsTo (spF + 0x318#64) .full (leBytes64 8#64) ∗
        ptsTo (spF + 0x328#64) .full (leBytes64 1#64) ∗ ptsTo (spF + 0x350#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_51Atom.id)) ∗
        ptsTo ((spF + 0x310#64) + 0x48#64) .full (leBytes128 (word128OfBytesLE cst16_off40Atom.bytes 0)) ∗
        ptsTo (spF + 0x378#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_46Atom.id)) ∗
        ptsTo (spF + 0x380#64) .full (leBytes128 (word128OfBytesLE cst16_off50Atom.bytes 0)) ∗
        ptsTo (spF + 0x3a0#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_48Atom.id)) ∗
        ptsTo ((spF + 0x310#64) + 0x98#64) .full (leBytes128 (word128OfBytesLE cst16_off60Atom.bytes 0)) ∗
        ptsTo (spF + 0x3c8#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_49Atom.id)) ∗
        ptsTo (spF + 0x3d0#64) .full (leBytes128 (word128OfBytesLE cst16_off70Atom.bytes 0)) ∗
        ptsTo (spF + 0x3f0#64) .full (leBytes64 (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_47Atom.id)) ∗
        ptsTo ((spF + 0x310#64) + 0xe8#64) .full (leBytes128 (word128OfBytesLE cst16_off80Atom.bytes 0)) ∗
        StoresPartBUninit spF ∗ rest) post := by
  unfold StoresPartBUninit
  rw [congrArg regsOwn (show rb = { rb with sp := spF, x8 := 8#64, simd := { rb.simd with v0 := word128OfBytesLE cst16_off90Atom.bytes 0 } } by
    cases rb; rename_i simd; cases simd; dsimp only at hs h8 hv0; rw [hs, h8, hv0])]
  sym_steps 25; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb7ac hrb7ac => ?_
  refine reaches_ent1 (pack_empty_stores_at_310 pl block hst320) (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
  exact reaches_perm (hk rb7ac (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac])
    (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]; exact hsimd)) (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem step_keygen_678_to_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr : BitVec 64} {pairsLen : Nat}
    {meName : List (BitVec 8)} {meDev : BitVec 8} {n : BitVec 32} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr) (h23 : rb.x23 = 0#64)
    (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (h27 : rb.x27 = 0#64) (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ (rb7ac : MachineRegs) (w40 w48 w58 : BitVec 64),
      rb7ac.sp = rb0.sp - 1248#64 → rb7ac.x0 = (rb0.sp - 1248#64) + 0x1b8#64 → rb7ac.x1 = (rb0.sp - 1248#64) + 0x78#64 →
      rb7ac.x2 = (rb0.sp - 1248#64) + 0x310#64 → rb7ac.x3 = 1#64 → rb7ac.x4 = 0#64 → rb7ac.x19 = cstrBufPtr →
      rb7ac.x20 = (rb0.sp - 1248#64) + 0x310#64 → rb7ac.x22 = (rb0.sp - 1248#64) + 0x310#64 →
      rb7ac.x23 = (rb0.sp - 1248#64) + 0x78#64 → rb7ac.x24 = BitVec.ofNat 64 pairsLen → rb7ac.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb7ac →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x7ac#64)
        (ctx ∗ regsOwn rb7ac ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ ptsToUninit (rb0.sp - 1248#64) 56 ∗
          ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 0#64) ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 w40) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 w48) ∗ ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 1#64) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 24 ∗
          CliCallOwn m.Block ((rb0.sp - 1248#64) + 0x78#64) .full (.keygen meName meDev n) ∗ ptsToUninit ((rb0.sp - 1248#64) + 0xb0#64) 264 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 344 ∗ StoresOwn pl m.Block ((rb0.sp - 1248#64) + 0x310#64) .full {} ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x450#64) 48 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x678#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ ptsToUninit (rb0.sp - 1248#64) 64 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 1#64) ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
        ParsedKeygenPost5c8 m.Block (rb0.sp - 1248#64) rb meName meDev n ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  obtain ⟨hc_pure, hc_ro⟩ := rodata_cst16_all (cliAllLoadedCtx_to_mainCore deps.loadedCtx)
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  set spF := rb0.sp - 1248#64
  refine reaches_add_ro hc_pure hc_ro fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => ?_
  unfold ParsedKeygenPost5c8; sym_open_inv as ⟨nameCap, namePtr, devWord, htr, hnc63, _, hx21, hx22, hx25⟩
  set w40 := BitVec.ofNat 64 meName.length; set w48 := devWord; set w58 := BitVec.ofNat 64 nameCap
  rw [AtomSep.ptsToUninit_add (addr := spF) (m := 56) (n := 8) (by decide), split_1056_for_678 spF, split_320_stores_open spF]
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow spF (mainStackRem m rstk) ∗
      ptsToUninit spF 56 ∗ ptsToUninit (spF + 56#64) 8 ∗ ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
      ptsToUninit (spF + 0x78#64) 16 ∗ ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 16 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
      ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x328#64) 8 ∗ ptsToUninit (spF + 0x350#64) 8 ∗ ptsToUninit (spF + 0x358#64) 16 ∗
      ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 16 ∗
      ptsToUninit (spF + 0x3c8#64) 8 ∗ ptsToUninit (spF + 0x3d0#64) 16 ∗ ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 16 ∗
      Cst16Ro pl ∗ StoresPartBUninit spF ∗ VecHeapOwn m.Block nameCap namePtr meName ∗
      ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0xb0#64) 264 ∗ ptsToUninit (spF + 0x1b8#64) 344 ∗ ptsToUninit (spF + 0x450#64) 48 ∗ rest)
    (by unfold StoresPartBUninit; sep_perm) ?_
  refine reaches_join_pair (spF + 0x40#64) (spF + 0x48#64) w40 w48 (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_join_pair (spF + 0x50#64) (spF + 0x58#64) 1#64 w58 (by bv_omega) (by sep_frame; exact Entails.rfl) ?_
  dsimp only [Cst16Ro]
  rw [congrArg regsOwn (show rb = { rb with sp := spF, x19 := cstrBufPtr, x23 := 0#64, x24 := BitVec.ofNat 64 pairsLen, x27 := 0#64, x29 := rb0.sp - 96#64 } by
    cases rb; dsimp only at hsp h19 h23 h24 h27 h29; rw [hsp, h19, h23, h24, h27, h29])]
  sym_steps 45; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb740 hrb740 => ?_
  have hcall56 := (spF_off_props 0x78 56 hspF_al hspF_ge hspF_bnd).2.2
  have hst320 := (spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd).2.2
  rw [← ptsToU64_pair_eq (spF + 0x40#64), ← ptsToU64_pair_eq (spF + 0x50#64)]; unfold ptsToU64
  rw [show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by bv_omega, show (spF + 0x50#64) + 8#64 = spF + 0x58#64 by bv_omega]
  refine reaches_ent1 (pack_keygen_callOwn_at_78 m.Block spF hcall56 (x26 := rb.x26) htr hx21 hx22 hx25 rfl rfl rfl) (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨hs740, hx8_740, hv0_740, hsm740, hx0_740, hx1_740, hx2_740, hx3_740, hx4_740, hx19_740, hx20_740, hx22_740, hx23_740, hx24_740, hx29_740⟩ :
      rb740.sp = spF ∧ rb740.x8 = 8#64 ∧ rb740.simd.v0 = word128OfBytesLE cst16_off90Atom.bytes 0 ∧ MainSimdPreserved rb0 rb740 ∧
      rb740.x0 = spF + 0x1b8#64 ∧ rb740.x1 = spF + 0x78#64 ∧ rb740.x2 = spF + 0x310#64 ∧ rb740.x3 = 1#64 ∧ rb740.x4 = 0#64 ∧
      rb740.x19 = cstrBufPtr ∧ rb740.x20 = spF + 0x310#64 ∧ rb740.x22 = spF + 0x310#64 ∧ rb740.x23 = spF + 0x78#64 ∧
      rb740.x24 = BitVec.ofNat 64 pairsLen ∧ rb740.x29 = rb0.sp - 96#64 :=
    ⟨by rw [hrb740], by rw [hrb740]; rfl, by rw [hrb740], by rw [hrb740]; exact hsimd, by rw [hrb740], by rw [hrb740], by rw [hrb740],
     by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740]⟩
  clear hrb740
  exact reaches_perm (step_740_to_7ac (rb := rb740) (sRem := mainStackRem m rstk)
    (rest := Cst16Ro pl ∗ ptsToUninit spF 56 ∗ ptsTo (spF + 0x38#64) .full (leBytes64 0#64) ∗
      ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗
      ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
      ptsToUninit (spF + 0x60#64) 24 ∗ CliCallOwn m.Block (spF + 0x78#64) .full (.keygen meName meDev n) ∗
      ptsToUninit (spF + 0xb0#64) 264 ∗ ptsToUninit (spF + 0x1b8#64) 344 ∗ ptsToUninit (spF + 0x450#64) 48 ∗ rest)
    m.Block hcode hspF_al hst320 hs740 hx8_740 hv0_740 hsm740 fun rb7ac a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      reaches_perm (hk rb7ac w40 w48 w58 a1 (a2.trans hx0_740) (a3.trans hx1_740) (a4.trans hx2_740) (a5.trans hx3_740) (a6.trans hx4_740)
        (a7.trans hx19_740) (a8.trans hx20_740) (a9.trans hx22_740) (a10.trans hx23_740) (a11.trans hx24_740) (a12.trans hx29_740) a13) (by sep_cancel))
    (by dsimp only [Cst16Ro]; sep_perm)

set_option maxHeartbeats 400000 in
/-- Post-parse `Call::Keygen` pipeline (`mainAtom + 0x550 .. +0x7ac`): frees `strVec`, sets empty
`stdin` (`x20 = 0 ≤ 1`), reads `"coins"` (`≤ FILE_CAP`), persists `CoinsState`, packs
`CliCallOwn .keygen` at `spF + 0x78` and empty `StoresOwn` at `spF + 0x310` (`C16`). -/
theorem main_postparse_keygen_ok
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv}
    (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb550 : MachineRegs} {cstrBufPtr strBufPtr : BitVec 64} {strCap pa0 sa0 : Nat}
    {meName : List (BitVec 8)} {meDev : BitVec 8} {n : BitVec 32}
    {entries : FsPath → Option FsEntry} {coinsBs : List (BitVec 8)}
    {pairs : List (BitVec 64 × List (BitVec 8))} {rest : SepProp}
    {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048)
    (hphys : 2 * IO_CALL_PHYS ≤ pa0) (hslots : 2 * IO_CALL_SLOTS ≤ sa0)
    (hcoins_ent : entries (normalizePath (cStringOfBytes coinsPathBytes)) = some (.file coinsBs))
    (hcoins_cap : coinsBs.length ≤ FILE_CAP)
    (hsp : rb550.sp = rb0.sp - 1248#64) (h29 : rb550.x29 = rb0.sp - 96#64)
    (h19 : rb550.x19 = cstrBufPtr) (h20 : rb550.x20 = strBufPtr)
    (h23 : rb550.x23 = BitVec.ofNat 64 strCap) (h24 : rb550.x24 = BitVec.ofNat 64 pairs.length)
    (hsimd : MainSimdPreserved rb0 rb550)
    (hk7ac : ∀ (pa2 sa2 : Nat) (cPtr w40 w48 w58 : BitVec 64) (rb7ac : MachineRegs),
      pa0 - 2 * IO_CALL_PHYS ≤ pa2 → sa0 - 2 * IO_CALL_SLOTS ≤ sa2 →
      rb7ac.sp = rb0.sp - 1248#64 → rb7ac.x0 = (rb0.sp - 1248#64) + 0x1b8#64 →
      rb7ac.x1 = (rb0.sp - 1248#64) + 0x78#64 → rb7ac.x2 = (rb0.sp - 1248#64) + 0x310#64 →
      rb7ac.x3 = 1#64 → rb7ac.x4 = 0#64 → rb7ac.x19 = cstrBufPtr →
      rb7ac.x20 = (rb0.sp - 1248#64) + 0x310#64 → rb7ac.x22 = (rb0.sp - 1248#64) + 0x310#64 →
      rb7ac.x23 = (rb0.sp - 1248#64) + 0x78#64 → rb7ac.x24 = BitVec.ofNat 64 pairs.length →
      rb7ac.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb7ac →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x7ac#64)
        (ctx ∗ regsOwn rb7ac ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
          ptsToUninit (rb0.sp - 1248#64) 56 ∗
          ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 0#64) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 w40) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 w48) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 1#64) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 w58) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 24 ∗
          CliCallOwn m.Block ((rb0.sp - 1248#64) + 0x78#64) .full (.keygen meName meDev n) ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0xb0#64) 264 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 344 ∗
          StoresOwn pl m.Block ((rb0.sp - 1248#64) + 0x310#64) .full {} ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x450#64) 48 ∗
          readSavedFrame rb0 ∗ RustVecU8Buf m.Block 0 1#64 [] ∗
          CoinsState pl .discarded cPtr coinsBs ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
          openatCap ∗ fsEntries .full entries ∗ m.Heap pa2 sa2 ∗ rest)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
            StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb')) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x550#64)
      (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
        ParsedKeygenAt550 m.Block (rb0.sp - 1248#64) rb550 meName meDev n ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ MainStrVecOwn m.Block strCap strBufPtr pairs ∗
        CoinsGlobalsOwn pl 1#64 0 ∗ openatCap ∗ fsEntries .full entries ∗ m.Heap pa0 sa0 ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hrm := cliAllLoadedCtx_to_mainCore deps.loadedCtx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hio_ctx : ctx ⊢ IoLoadedCtx pl := Entails.trans hrm (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hven_564 := deps.placement.hrm.no_veneers mainAtom.id 0x564; have hven_5c4 := deps.placement.hrm.no_veneers mainAtom.id 0x5c4
  have hcoins_ro := rodata_extract lanon_003f00a79e91920624d59726495b7b90_97Atom coinsPathBytes (Entails.trans hrm (by unfold CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart2; sep_cancel))
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd
  set spF := rb0.sp - 1248#64
  have hne_emp : pairs.isEmpty = false := by cases pairs with | nil => simp at hne | cons _ _ => rfl
  unfold ParsedKeygenAt550; sym_open_inv as ⟨nameCap, namePtr, devWord, htr, hnc63, hx21_0, hx22_0, hx25_0, hx28_0⟩
  refine reaches_bupd_focus (mainStrVecOwn_dealloc m.Block hne_emp) (by sep_frame; exact Entails.rfl)
    (postTarget := ⌜strBufPtr ≠ 0#64 ∧ 4 ≤ strCap ∧ strCap ≤ 4096⌝ ∗ (ptsToUninit strBufPtr (16 * strCap) ∗ m.Block strBufPtr (16 * strCap) ∗ _))
    (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hstr_nz, hcap4, hcap4096⟩ => ?_)
  rw [congrArg regsOwn (show rb550 = { rb550 with
      sp := spF, x19 := cstrBufPtr, x20 := strBufPtr, x21 := n.zeroExtend 64, x22 := namePtr,
      x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairs.length, x25 := speTagBaseWord, x28 := 0#64, x29 := rb0.sp - 96#64 } by
    cases rb550; dsimp only at hsp h19 h20 hx21_0 hx22_0 h23 h24 hx25_0 hx28_0 h29
    rw [hsp, h19, h20, hx21_0, hx22_0, h23, h24, hx25_0, hx28_0, h29])]
  sym_steps 1; sym_branch hbr_sc0
  · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_sc0) (by omega)
  have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  sym_steps 3; rw [lsl4_cap hcap4096]
  sym_call (dealloc_no_refund_in_runtime_ctx m strBufPtr (16 * strCap) pa0 sa0 deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
  have hsm68 := mainSimdPreserved_step hsimd hcs; clear hcs
  rw [split_1056_stdin24 spF, AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 16) (n := 8) (by decide), show (spF + 0x60#64) + 16#64 = spF + 0x70#64 by bv_omega]
  sym_steps 4; sym_branch hbr_hi; sym_steps 8
  refine reaches_add_ro (P := (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64) hcoins_ro.1 hcoins_ro.2 fun hcp_bnd => ?_
  refine reaches_forget_stdin24 spF 0#64 1#64 0#64 (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨hsb8_nz, hsb8_al, hsb8_bnd⟩ := spF_off_props 0x1b8 24 hspF_al hspF_ge hspF_bnd
  have hs_rf_stk : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  have hp0 : IO_CALL_PHYS ≤ pa0 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) hphys
  have hs0 : IO_CALL_SLOTS ≤ sa0 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) hslots
  have hcode_c : (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes) ⊢ CodeAtomLoaded mainAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  rw [split_1056_coins spF]; sym_steps 5
  sym_call (AtomSep.AbiCallOk.mono_ctx (sepConj_elim_left ctx _)
    (read_file_coins_sym_ok m (spF + 0x1b8#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .full entries (some coinsBs) pa0 sa0 deps.placement.io hio_ctx deps.mallocCtx))
  have hsm5c8 := mainSimdPreserved_step hsm68 hcs; clear hcs
  simp only [hcoins_cap, ↓reduceIte]; sym_open_inv as ⟨cCap, cPtr, pa2, sa2, hcc_le, hpa2, hsa2⟩
  have hcc63 : cCap < 2 ^ 63 := by unfold FILE_CAP at hcc_le; omega
  have hpair_c := ptsToU64_pair_eq (spF + 0x1b8#64) (BitVec.ofNat 64 cCap) cPtr
  rw [show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by bv_omega] at hpair_c
  refine reaches_ent1 (Entails.of_eq hpair_c) (by sep_frame; exact Entails.rfl) ?_
  unfold ptsToU64; sym_steps 2; sym_branch hbr_c1
  · exfalso; exact ofNat_add_one_ne_zero hcc63 (beq_iff_eq.mp hbr_c1)
  sym_steps 1; sym_branch hbr_in1
  have hnext_al := deps.placement.coins.next_align; have hleft_al := deps.placement.coins.left_align
  unfold CoinsGlobalsOwn ptsToU64; sym_steps 8
  refine reaches_bupd_focus (rustVecU8Buf_leak_persist pl m.Block (cap := cCap) (ptr := cPtr) (bs := coinsBs) hcc63)
    (by unfold CoinsGlobalsOwn ptsToU64; sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_forget_coins24 spF (BitVec.ofNat 64 cCap) cPtr (BitVec.ofNat 64 coinsBs.length) (by sep_frame; exact Entails.rfl) ?_
  sym_branch hbr_ne_send; refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb678 hrb678 => ?_
  have hx21_678 : rb678.x21 = n.zeroExtend 64 := by
    rw [hrb678]; dsimp only; rw [show BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) = 0#64 from rfl, BitVec.zero_or]; bv_omega
  refine reaches_ent1 (by unfold ParsedKeygenPost5c8; refine Entails.trans ?_ (sepExists_intro _ nameCap)
                          refine Entails.trans ?_ (sepExists_intro _ namePtr); refine Entails.trans ?_ (sepExists_intro _ devWord)
                          exact pure_sepConj_intro_left ⟨htr, hnc63, by rw [hrb678]; rfl, hx21_678, by rw [hrb678], by rw [hrb678]⟩ Entails.rfl :
      (ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 meName.length)) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 devWord) ∗
        ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nameCap)) ∗ VecHeapOwn m.Block nameCap namePtr meName) ⊢
        ParsedKeygenPost5c8 m.Block spF rb678 meName meDev n)
    (by sep_frame; exact Entails.rfl) ?_
  have hbuf0 : emp ⊢ RustVecU8Buf m.Block 0 1#64 [] := by unfold RustVecU8Buf; simp only [↓reduceIte]; exact AtomSep.pure_intro ⟨trivial, by decide⟩
  refine reaches_perm (step_keygen_678_to_7ac deps (rb := rb678) (cstrBufPtr := cstrBufPtr) (pairsLen := pairs.length) (meName := meName) (meDev := meDev) (n := n)
    (rest := readSavedFrame rb0 ∗ RustVecU8Buf m.Block 0 1#64 [] ∗ CoinsState pl .discarded cPtr coinsBs ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
      openatCap ∗ fsEntries .full entries ∗ m.Heap pa2 sa2 ∗ rest)
    hsp0_al hsp0_bnd (by rw [hrb678]) (by rw [hrb678]) (by rw [hrb678]) (by rw [hrb678]) (by rw [hrb678]) (by rw [hrb678]) (by rw [hrb678]; exact hsm5c8)
    fun rb7ac w40 w48 w58 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      reaches_perm (hk7ac pa2 sa2 cPtr w40 w48 w58 rb7ac (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) (by sep_perm)) ?_
  refine Entails.trans (by sep_cancel : _ ⊢ emp ∗ (ctx ∗ regsOwn rb678 ∗ StackBelow spF (mainStackRem m rstk) ∗
      ptsToUninit spF 64 ∗ ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗ ptsToUninit (spF + 0x60#64) 1056 ∗
      ParsedKeygenPost5c8 m.Block spF rb678 meName meDev n ∗ readSavedFrame rb0 ∗ CoinsState pl .discarded cPtr coinsBs ∗
      MainCstrBufOwn m.Block cstrBufPtr pairs ∗ openatCap ∗ fsEntries .full entries ∗ m.Heap pa2 sa2 ∗ rest)) ?_
  exact Entails.trans (sepConj_mono_left _ hbuf0) (by sep_perm)

end LibsignalBinary.Proofs.Cli.MainExecParseKeygen
