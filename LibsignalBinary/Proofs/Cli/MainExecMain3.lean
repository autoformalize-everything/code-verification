/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Cli.Coins -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.IoDefs
public import LibsignalBinary.Proofs.Cli.MainExecDefs
public import LibsignalBinary.Proofs.Cli.MainExecParse1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse5 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecParse7 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.MainExecMain2a -- proof-setup: allow-public-import
public import GeneratedLean.CliAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Cli.Base
import LibsignalBinary.Proofs.Cli.ExtDepsTypes
import LibsignalBinary.Proofs.Cli.ExtDepsPlacement
import LibsignalBinary.Proofs.Cli.HrmSpecs
import LibsignalBinary.Proofs.Cli.IoBase
import LibsignalBinary.Proofs.Cli.ParseAlloc
import LibsignalBinary.Proofs.Cli.StoresDrop1
import LibsignalBinary.Proofs.Cli.MainExecParse2
import LibsignalBinary.Proofs.Cli.MainExecCommit
import LibsignalBinary.Proofs.Cli.MainExecMain1
import LibsignalBinary.Proofs.Cli.MainExecMain2

/-!
# `libsignal-cli` Post-Parse `main` Stages (`+0x550 .. +0x7ac`) (`Cli.MainExecMain3`)

Proves `main_post_parse_to_7ac` (`mainAtom + 0x550 .. +0x7ac`) for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.MainExecMain3

open Arm64 ProofLib
open Arm64.Process (ProcessOutcome bytesOfString)
open AtomSep (SepProp SepPersistent Entails CodeAtomLoaded RODataAtomLoaded MachineRegs StackBelow CalleeSavedPreserved
  Reaches cStringOfBytes emp ptsTo ptsToU64 ptsToUninit ptsTo_append regsOwn fdCredit fsEntries stdinStream
  pure_sepConj_intro_left sepConj_elim_left sepExists_intro)
open AtomSep.ObjLink (LinkPlacement ObjDataAtom roDataAtomLoaded_bounds roDataAtomLoaded_noRelocs)
open VerifiedLibraries.Mallocng (MallocngIface)
open LibsignalBinary.Proofs.Runtime.Defs (openatCap openatCap_intro)
open LibsignalBinary.Proofs.Cli.Coins (nextGlobalAtom leftGlobalAtom CoinsGlobalsOwn CoinsState)
open LibsignalBinary.Proofs.Cli.ExtDepsTypes (CliCallVal CliCallOwn StoresOwn)
open LibsignalBinary.Proofs.Cli.ExtDepsPlacement (CliMainDataCtx CliMainDataCtxPart1 CliMainDataCtxPart2 CliMainCoreLoadedCtx)
open LibsignalBinary.Proofs.Cli.HrmSpecs (cliAllLoadedCtx_to_mainCore)
open LibsignalBinary.Proofs.Cli.IoBase (IoLoadedCtx)
open LibsignalBinary.Proofs.Cli.IoDefs (STDIN_CAP FILE_CAP IO_CALL_PHYS IO_CALL_SLOTS RustVecU8Buf readSavedFrame
  reaches_bupd_focus readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append)
open LibsignalBinary.Proofs.Cli.ParseAlloc (ptsToU64_pair_eq)
open LibsignalBinary.Proofs.Cli.StoresDrop1 (freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30
  dealloc_no_refund_in_runtime_ctx ofNat64_eq_zero_iff)
open LibsignalBinary.Proofs.Cli.MainExecDefs (coinsPathBytes mainStackNeed MainCalleeDeps MainSimdPreserved dirHdrBytes empty_storesOwn_of_hdrs)
open LibsignalBinary.Proofs.Cli.MainExecParse1 (MainCstrBufOwn MainStrVecOwn mainStrVecOwn_dealloc)
open LibsignalBinary.Proofs.Cli.MainExecParse2 (mainSimdPreserved_step)
open LibsignalBinary.Proofs.Cli.MainExecParse3 (mainStackRem spF_props)
open LibsignalBinary.Proofs.Cli.MainExecParse5 (VecHeapOwn ParsedCallAt550)
open LibsignalBinary.Proofs.Cli.MainExecParse7 (ValidCliArgv)
open LibsignalBinary.Proofs.Cli.MainExecCommit (reaches_inspect_any reaches_ent1)
open LibsignalBinary.Proofs.Cli.MainExecMain1 (rodata_extract)
open LibsignalBinary.Proofs.Cli.MainExecMain2a (MAX_SEND_PLAINTEXT reaches_perm orr_hi32_lo32 msb_ofNat_false_of_lt
  ofNat_add_one_ne_zero reaches_materialize_u64 rustVecU8Buf_leak_persist ParsedCallPost5c8 CallHeapAt678
  parsedCallPost5c8_to_678 pack_callOwn_at_78)
open LibsignalBinary.Proofs.Cli.MainExecMain2 (CoinsSretPost ctx_dup ctx_pure_and reaches_add_ro reaches_join_pair
  spF_off_props split_1056_stdin24 reaches_forget_stdin24 step_568_send_recv parsedCallPost5c8_congr parsed_call_send_iff
  main_cleanup_at_624 main_send_over1m_at_610 split_1056_coins reaches_forget_coins24 readFileCoinsSpec_frameX16
  readFileCoinsSpec_frameX30 read_file_coins_sym_ok)
open LibsignalBinary.Generated.Cli (mainAtom cst8Atom cst16_off40Atom cst16_off50Atom cst16_off60Atom cst16_off70Atom
  cst16_off80Atom cst16_off90Atom lanon_003f00a79e91920624d59726495b7b90_46Atom lanon_003f00a79e91920624d59726495b7b90_47Atom
  lanon_003f00a79e91920624d59726495b7b90_48Atom lanon_003f00a79e91920624d59726495b7b90_49Atom
  lanon_003f00a79e91920624d59726495b7b90_51Atom lanon_003f00a79e91920624d59726495b7b90_53Atom lanon_003f00a79e91920624d59726495b7b90_97Atom)

attribute [local simp] readFileCoinsSpec_frameX16 readFileCoinsSpec_frameX30 freeBlockNoRefundSpec_frameX16
  freeBlockNoRefundSpec_frameX30 readSlice_zero_leBytes64_pair readSlice_zero_leBytes64_pair_append

/-! ## 1. Pure `ValidCliArgv` Helpers & `Stores::open()` Decomposition Lemmas -/

@[expose] def validEffInput (v : ValidCliArgv) (origStdin : List (BitVec 8)) : List (BitVec 8) :=
  match v with | .init _ _ => [] | .send _ | .recv _ => origStdin
@[expose] def validWithinStdinCap (v : ValidCliArgv) (origStdin : List (BitVec 8)) : Bool :=
  match v with | .init _ _ => true | .send _ | .recv _ => decide (origStdin.length ≤ STDIN_CAP)
@[expose] def validIsSend : ValidCliArgv → Bool | .send _ => true | _ => false

private theorem lsl4_cap {n : Nat} (hn : n ≤ 4096) : (BitVec.ofNat 64 n) <<< 4 = BitVec.ofNat 64 (16 * n) := by
  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
      show 2 ^ 4 = 16 from rfl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private theorem rodata_cst16 {pl : LinkPlacement} {ctx : SepProp} (atom : ObjDataAtom) (hctx : ctx ⊢ RODataAtomLoaded atom pl)
    (hal16 : Nat.max atom.align 1 = 16 := by decide) (hsz16 : atom.size = 16 := by decide) (hnorel : atom.relocs = [] := by rfl) (hlen : atom.bytes.length = atom.size := by decide) :
    (ctx ⊢ ⌜(pl.atomAddr atom.id).toNat % 16 = 0 ∧ (pl.atomAddr atom.id).toNat + 16 ≤ 2 ^ 64⌝) ∧ (ctx ⊢ ptsTo (pl.atomAddr atom.id) .discarded atom.bytes) := by
  refine ⟨Entails.trans hctx (Entails.trans (roDataAtomLoaded_bounds atom pl) ?_), Entails.trans hctx (roDataAtomLoaded_noRelocs hnorel hlen)⟩
  rw [hal16, hsz16]; exact AtomSep.pure_elim fun ⟨ha, hb⟩ => AtomSep.pure_intro ⟨ha, by omega⟩

private theorem split_1056_for_678 (spF : BitVec 64) :
    ptsToUninit (spF + 0x60#64) 1056 =
      (ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0x78#64) 16 ∗ ptsToUninit (spF + 0x88#64) 16 ∗
        ptsToUninit (spF + 0x98#64) 16 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗ ptsToUninit (spF + 0xb0#64) 264 ∗
        ptsToUninit (spF + 0x1b8#64) 344 ∗ ptsToUninit (spF + 0x310#64) 320 ∗ ptsToUninit (spF + 0x450#64) 48) := by
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 24) (n := 1032) (by decide), show (spF + 0x60#64) + BitVec.ofNat 64 24 = spF + 0x78#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x78#64) (m := 16) (n := 1016) (by decide), show (spF + 0x78#64) + BitVec.ofNat 64 16 = spF + 0x88#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x88#64) (m := 16) (n := 1000) (by decide), show (spF + 0x88#64) + BitVec.ofNat 64 16 = spF + 0x98#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x98#64) (m := 16) (n := 984) (by decide), show (spF + 0x98#64) + BitVec.ofNat 64 16 = spF + 0xa8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0xa8#64) (m := 8) (n := 976) (by decide), show (spF + 0xa8#64) + BitVec.ofNat 64 8 = spF + 0xb0#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0xb0#64) (m := 264) (n := 712) (by decide), show (spF + 0xb0#64) + BitVec.ofNat 64 264 = spF + 0x1b8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x1b8#64) (m := 344) (n := 368) (by decide), show (spF + 0x1b8#64) + BitVec.ofNat 64 344 = spF + 0x310#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x310#64) (m := 320) (n := 48) (by decide), show (spF + 0x310#64) + BitVec.ofNat 64 320 = spF + 0x450#64 by rw [BitVec.add_assoc]; rfl]

private theorem uninit40_8_8_8_16 (q : BitVec 64) :
    ptsToUninit q 40 = (ptsToUninit q 8 ∗ ptsToUninit (q + 8#64) 8 ∗ ptsToUninit (q + 16#64) 8 ∗ ptsToUninit (q + 24#64) 16) := by
  rw [AtomSep.ptsToUninit_add (addr := q) (m := 8) (n := 32) (by decide),
      AtomSep.ptsToUninit_add (addr := q + 8#64) (m := 8) (n := 24) (by decide), show (q + 8#64) + 8#64 = q + 16#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 8) (n := 16) (by decide), show (q + 16#64) + 8#64 = q + 24#64 by rw [BitVec.add_assoc]; rfl]

private theorem uninit32_8x4 (q : BitVec 64) :
    ptsToUninit q 32 = (ptsToUninit q 8 ∗ ptsToUninit (q + 8#64) 8 ∗ ptsToUninit (q + 16#64) 8 ∗ ptsToUninit (q + 24#64) 8) := by
  rw [AtomSep.ptsToUninit_add (addr := q) (m := 8) (n := 24) (by decide),
      AtomSep.ptsToUninit_add (addr := q + 8#64) (m := 8) (n := 16) (by decide),
      show (q + 8#64) + 8#64 = q + 16#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := q + 16#64) (m := 8) (n := 8) (by decide),
      show (q + 16#64) + 8#64 = q + 24#64 by rw [BitVec.add_assoc]; rfl]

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
  rw [AtomSep.ptsToUninit_add (addr := spF + 0x310#64) (m := 32) (n := 288) (by decide), show (spF + 0x310#64) + 32#64 = spF + 0x330#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x330#64) (m := 16) (n := 272) (by decide), AtomSep.ptsToUninit_add (addr := spF + 0x330#64) (m := 8) (n := 8) (by decide),
      show (spF + 0x330#64) + 8#64 = spF + 0x338#64 by rw [BitVec.add_assoc]; rfl, show (spF + 0x330#64) + 16#64 = spF + 0x340#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x340#64) (m := 40) (n := 232) (by decide), show (spF + 0x340#64) + 40#64 = spF + 0x368#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x368#64) (m := 40) (n := 192) (by decide), show (spF + 0x368#64) + 40#64 = spF + 0x390#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x390#64) (m := 40) (n := 152) (by decide), show (spF + 0x390#64) + 40#64 = spF + 0x3b8#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x3b8#64) (m := 40) (n := 112) (by decide), show (spF + 0x3b8#64) + 40#64 = spF + 0x3e0#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x3e0#64) (m := 40) (n := 72) (by decide), show (spF + 0x3e0#64) + 40#64 = spF + 0x408#64 by rw [BitVec.add_assoc]; rfl,
      AtomSep.ptsToUninit_add (addr := spF + 0x408#64) (m := 40) (n := 32) (by decide), show (spF + 0x408#64) + 40#64 = spF + 0x430#64 by rw [BitVec.add_assoc]; rfl,
      uninit32_8x4 (spF + 0x310#64), uninit40_8_8_8_16 (spF + 0x340#64), uninit40_8_8_8_16 (spF + 0x368#64), uninit40_8_8_8_16 (spF + 0x390#64),
      uninit40_8_8_8_16 (spF + 0x3b8#64), uninit40_8_8_8_16 (spF + 0x3e0#64), uninit40_8_8_8_16 (spF + 0x408#64), uninit32_8x4 (spF + 0x430#64)]
  simp only [BitVec.add_assoc, AtomSep.sepConj_assoc]; rfl

private theorem join_dirHdr40 (p pp : BitVec 64) (plen : Nat) :
    (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 8#64) ∗
      ptsTo (p + 16#64) .full (leBytes64 0#64) ∗ ptsTo (p + 24#64) .full (leBytes64 pp) ∗
      ptsTo (p + 32#64) .full (leBytes64 (BitVec.ofNat 64 plen))) =
    ptsTo p .full (dirHdrBytes 0 8#64 0 pp plen) := by
  dsimp only [dirHdrBytes]
  rw [ptsTo_append (by change 32 + 8 ≤ 2 ^ 64; decide), ptsTo_append (by change 24 + 8 ≤ 2 ^ 64; decide),
      ptsTo_append (by change 16 + 8 ≤ 2 ^ 64; decide), ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide),
      show BitVec.ofNat 64 (leBytes64 0#64).length = 8#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64).length = 16#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64).length = 24#64 from rfl,
      show BitVec.ofNat 64 (leBytes64 0#64 ++ leBytes64 8#64 ++ leBytes64 0#64 ++ leBytes64 pp).length = 32#64 from rfl]
  simp only [AtomSep.sepConj_assoc]

private theorem split_simd_cst16 (q : BitVec 64) (bs : List (BitVec 8)) (plen : Nat)
    (heq : leBytes128 (word128OfBytesLE bs 0) = leBytes64 (BitVec.ofNat 64 plen) ++ leBytes64 0#64 := by decide) :
    ptsTo q .full (leBytes128 (word128OfBytesLE bs 0)) =
      (ptsTo q .full (leBytes64 (BitVec.ofNat 64 plen)) ∗ ptsTo (q + 8#64) .full (leBytes64 0#64)) := by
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
      split_simd_cst16 ((spF + 0x310#64) + 0xe8#64) cst16_off80Atom.bytes 17, split_simd_cst16 (spF + 0x420#64) cst16_off90Atom.bytes 8,
      show (spF + 0x310#64) + 0x48#64 = spF + 0x358#64 by rw [BitVec.add_assoc]; rfl, show (spF + 0x358#64) + 8#64 = spF + 0x360#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x380#64) + 8#64 = spF + 0x388#64 by rw [BitVec.add_assoc]; rfl, show (spF + 0x310#64) + 0x98#64 = spF + 0x3a8#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x3a8#64) + 8#64 = spF + 0x3b0#64 by rw [BitVec.add_assoc]; rfl, show (spF + 0x3d0#64) + 8#64 = spF + 0x3d8#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x310#64) + 0xe8#64 = spF + 0x3f8#64 by rw [BitVec.add_assoc]; rfl, show (spF + 0x3f8#64) + 8#64 = spF + 0x400#64 by rw [BitVec.add_assoc]; rfl,
      show (spF + 0x420#64) + 8#64 = spF + 0x428#64 by rw [BitVec.add_assoc]; rfl]; simp only [AtomSep.sepConj_assoc]
  rw [hd 0x310#64 0x318#64 0x320#64 0x328#64 0x330#64 _ 0 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x338#64 0x340#64 0x348#64 0x350#64 0x358#64 _ 10 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x360#64 0x368#64 0x370#64 0x378#64 0x380#64 _ 15 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x388#64 0x390#64 0x398#64 0x3a0#64 0x3a8#64 _ 23 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x3b0#64 0x3b8#64 0x3c0#64 0x3c8#64 0x3d0#64 _ 26 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x3d8#64 0x3e0#64 0x3e8#64 0x3f0#64 0x3f8#64 _ 17 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      hd 0x400#64 0x408#64 0x410#64 0x418#64 0x420#64 _ 8 _ (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl) (by rw [BitVec.add_assoc]; rfl),
      show spF + 0x430#64 = (spF + 0x428#64) + 8#64 by rw [BitVec.add_assoc]; rfl, show spF + 0x438#64 = (spF + 0x428#64) + 16#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x440#64 = (spF + 0x428#64) + 24#64 by rw [BitVec.add_assoc]; rfl, show spF + 0x448#64 = (spF + 0x428#64) + 32#64 by rw [BitVec.add_assoc]; rfl,
      join_dirHdr40 (spF + 0x428#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_53Atom.id) 6,
      show spF + 0x338#64 = (spF + 0x310#64) + 40#64 by rw [BitVec.add_assoc]; rfl, show spF + 0x360#64 = (spF + 0x310#64) + 80#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x388#64 = (spF + 0x310#64) + 120#64 by rw [BitVec.add_assoc]; rfl, show spF + 0x3b0#64 = (spF + 0x310#64) + 160#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x3d8#64 = (spF + 0x310#64) + 200#64 by rw [BitVec.add_assoc]; rfl, show spF + 0x400#64 = (spF + 0x310#64) + 240#64 by rw [BitVec.add_assoc]; rfl,
      show spF + 0x428#64 = (spF + 0x310#64) + 280#64 by rw [BitVec.add_assoc]; rfl]
  exact empty_storesOwn_of_hdrs pl block hst320

/-! ## 2. Stage `+0x678 .. +0x7ac` (`Stores::open()` & `CliCallOwn`) -/

private def StoresPartBUninit (spF : BitVec 64) : SepProp :=
  ptsToUninit (spF + 0x310#64) 8 ∗ ptsToUninit (spF + 0x320#64) 8 ∗ ptsToUninit (spF + 0x330#64) 8 ∗ ptsToUninit (spF + 0x338#64) 8 ∗
  ptsToUninit (spF + 0x340#64) 8 ∗ ptsToUninit (spF + 0x348#64) 8 ∗ ptsToUninit (spF + 0x368#64) 8 ∗ ptsToUninit (spF + 0x370#64) 8 ∗
  ptsToUninit (spF + 0x390#64) 8 ∗ ptsToUninit (spF + 0x398#64) 8 ∗ ptsToUninit (spF + 0x3b8#64) 8 ∗ ptsToUninit (spF + 0x3c0#64) 8 ∗
  ptsToUninit (spF + 0x3e0#64) 8 ∗ ptsToUninit (spF + 0x3e8#64) 8 ∗ ptsToUninit (spF + 0x408#64) 8 ∗
  ptsToUninit (spF + 0x410#64) 8 ∗ ptsToUninit (spF + 0x418#64) 8 ∗ ptsToUninit (spF + 0x420#64) 16 ∗ ptsToUninit (spF + 0x430#64) 8 ∗
  ptsToUninit (spF + 0x438#64) 8 ∗ ptsToUninit (spF + 0x440#64) 8 ∗ ptsToUninit (spF + 0x448#64) 8

set_option maxHeartbeats 400000 in
private theorem step_740_to_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (block : BitVec 64 → Nat → SepProp)
    {rb0 rb : MachineRegs} {spF : BitVec 64} {sRem : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl) (hspF_al : spF.toNat % 16 = 0) (hst320 : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64)
    (hs : rb.sp = spF) (h8 : rb.x8 = 8#64)
    (hv0 : rb.simd.v0 = word128OfBytesLE cst16_off90Atom.bytes 0) (hsimd : MainSimdPreserved rb0 rb)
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
  let rb_in : MachineRegs := { rb with sp := spF, x8 := 8#64, simd := { rb.simd with v0 := word128OfBytesLE cst16_off90Atom.bytes 0 } }
  have hrb_eq : rb = rb_in := by cases rb; rename_i simd; cases simd; dsimp only [rb_in] at hs h8 hv0 ⊢; rw [hs, h8, hv0]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq; sym_steps 25
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb7ac hrb7ac => ?_
  refine reaches_ent1 (pack_empty_stores_at_310 pl block hst320) (by simp only [BitVec.add_assoc]; sep_frame; exact Entails.rfl) ?_
  exact reaches_perm (hk rb7ac (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac])
    (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]) (by rw [hrb7ac]; exact hsimd)) (by sep_cancel)

set_option maxHeartbeats 400000 in
private theorem main_step_678_to_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    (call : CliCallVal) {rb0 rb : MachineRegs} {cstrBufPtr inPtr : BitVec 64} {inCap inpLen pairsLen : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hsp : rb.sp = rb0.sp - 1248#64) (h19 : rb.x19 = cstrBufPtr) (h23 : rb.x23 = BitVec.ofNat 64 inCap)
    (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (h27 : rb.x27 = BitVec.ofNat 64 inpLen) (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ (rb7ac : MachineRegs) (w40 w48 w58 : BitVec 64),
      rb7ac.sp = rb0.sp - 1248#64 → rb7ac.x0 = (rb0.sp - 1248#64) + 0x1b8#64 → rb7ac.x1 = (rb0.sp - 1248#64) + 0x78#64 →
      rb7ac.x2 = (rb0.sp - 1248#64) + 0x310#64 → rb7ac.x3 = inPtr → rb7ac.x4 = BitVec.ofNat 64 inpLen →
      rb7ac.x19 = cstrBufPtr → rb7ac.x20 = (rb0.sp - 1248#64) + 0x310#64 → rb7ac.x22 = (rb0.sp - 1248#64) + 0x310#64 →
      rb7ac.x23 = (rb0.sp - 1248#64) + 0x78#64 → rb7ac.x24 = BitVec.ofNat 64 pairsLen → rb7ac.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb7ac →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x7ac#64)
        (ctx ∗ regsOwn rb7ac ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ ptsToUninit (rb0.sp - 1248#64) 56 ∗
          ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗ ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 w40) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 w48) ∗ ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 inPtr) ∗
          ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 24 ∗
          CliCallOwn m.Block ((rb0.sp - 1248#64) + 0x78#64) .full call ∗ ptsToUninit ((rb0.sp - 1248#64) + 0xb0#64) 264 ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 344 ∗ StoresOwn pl m.Block ((rb0.sp - 1248#64) + 0x310#64) .full {} ∗
          ptsToUninit ((rb0.sp - 1248#64) + 0x450#64) 48 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x678#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗ ptsToUninit (rb0.sp - 1248#64) 64 ∗
        ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 inPtr) ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗
        ParsedCallPost5c8 m.Block (rb0.sp - 1248#64) rb call ∗ rest) post := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  obtain ⟨hc_pure, hc_ro⟩ := rodata_cst16_all (cliAllLoadedCtx_to_mainCore deps.loadedCtx)
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd; set spF := rb0.sp - 1248#64
  refine reaches_add_ro hc_pure hc_ro fun ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ => ?_
  refine reaches_ent1 (parsedCallPost5c8_to_678 m.Block spF rb call) (by sep_frame; exact Entails.rfl) ?_; sym_open_inv as ⟨w40, w48, w58⟩
  rw [AtomSep.ptsToUninit_add (addr := spF) (m := 56) (n := 8) (by decide), split_1056_for_678 spF, split_320_stores_open spF]
  refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 56 ∗ ptsToUninit (spF + 56#64) 8 ∗
      ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗ ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗ ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗
      ptsToUninit (spF + 0x78#64) 16 ∗ ptsToUninit (spF + 0x88#64) 16 ∗ ptsToUninit (spF + 0x98#64) 16 ∗ ptsToUninit (spF + 0xa8#64) 8 ∗
      ptsToUninit (spF + 0x318#64) 8 ∗ ptsToUninit (spF + 0x328#64) 8 ∗ ptsToUninit (spF + 0x350#64) 8 ∗ ptsToUninit (spF + 0x358#64) 16 ∗
      ptsToUninit (spF + 0x378#64) 8 ∗ ptsToUninit (spF + 0x380#64) 16 ∗ ptsToUninit (spF + 0x3a0#64) 8 ∗ ptsToUninit (spF + 0x3a8#64) 16 ∗
      ptsToUninit (spF + 0x3c8#64) 8 ∗ ptsToUninit (spF + 0x3d0#64) 16 ∗ ptsToUninit (spF + 0x3f0#64) 8 ∗ ptsToUninit (spF + 0x3f8#64) 16 ∗
      Cst16Ro pl ∗ StoresPartBUninit spF ∗ CallHeapAt678 m.Block rb.x21 rb.x22 rb.x25 rb.x26 w40 w48 w58 call ∗
      ptsToUninit (spF + 0x60#64) 24 ∗ ptsToUninit (spF + 0xb0#64) 264 ∗ ptsToUninit (spF + 0x1b8#64) 344 ∗ ptsToUninit (spF + 0x450#64) 48 ∗ rest)
    (by unfold StoresPartBUninit; sep_perm) ?_
  refine reaches_join_pair (spF + 0x40#64) (spF + 0x48#64) w40 w48 (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) ?_
  refine reaches_join_pair (spF + 0x50#64) (spF + 0x58#64) inPtr w58 (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) ?_; dsimp only [Cst16Ro]
  let rb_in : MachineRegs := { rb with sp := spF, x19 := cstrBufPtr, x23 := BitVec.ofNat 64 inCap, x24 := BitVec.ofNat 64 pairsLen, x27 := BitVec.ofNat 64 inpLen, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp h19 h23 h24 h27 h29 ⊢; rw [hsp, h19, h23, h24, h27, h29]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq; sym_steps 45
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb740 hrb740 => ?_
  have hcall56 : (spF + 0x78#64).toNat + 56 ≤ 2 ^ 64 := (spF_off_props 0x78 56 hspF_al hspF_ge hspF_bnd).2.2
  have hst320 : (spF + 0x310#64).toNat + 320 ≤ 2 ^ 64 := (spF_off_props 0x310 320 hspF_al hspF_ge hspF_bnd).2.2
  rw [← ptsToU64_pair_eq (spF + 0x40#64), ← ptsToU64_pair_eq (spF + 0x50#64)]; unfold ptsToU64
  rw [show (spF + 0x40#64) + 8#64 = spF + 0x48#64 by rw [BitVec.add_assoc]; rfl, show (spF + 0x50#64) + 8#64 = spF + 0x58#64 by rw [BitVec.add_assoc]; rfl]
  refine reaches_ent1 (pack_callOwn_at_78 m.Block spF hcall56 rb.x21 rb.x22 rb.x25 rb.x26 w40 w48 w58 call) (by sep_frame; exact Entails.rfl) ?_
  obtain ⟨hs740, hx8_740, hv0_740, hsm740, hx0_740, hx1_740, hx2_740, hx3_740, hx4_740, hx19_740, hx20_740, hx22_740, hx23_740, hx24_740, hx29_740⟩ :
      rb740.sp = spF ∧ rb740.x8 = 8#64 ∧ rb740.simd.v0 = word128OfBytesLE cst16_off90Atom.bytes 0 ∧ MainSimdPreserved rb0 rb740 ∧
      rb740.x0 = spF + 0x1b8#64 ∧ rb740.x1 = spF + 0x78#64 ∧ rb740.x2 = spF + 0x310#64 ∧ rb740.x3 = inPtr ∧ rb740.x4 = BitVec.ofNat 64 inpLen ∧
      rb740.x19 = cstrBufPtr ∧ rb740.x20 = spF + 0x310#64 ∧ rb740.x22 = spF + 0x310#64 ∧ rb740.x23 = spF + 0x78#64 ∧ rb740.x24 = BitVec.ofNat 64 pairsLen ∧ rb740.x29 = rb0.sp - 96#64 :=
    ⟨by rw [hrb740], by rw [hrb740]; rfl, by rw [hrb740], by rw [hrb740]; exact hsimd, by rw [hrb740], by rw [hrb740], by rw [hrb740],
     by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740], by rw [hrb740]⟩; clear hrb740
  exact reaches_perm (step_740_to_7ac (rb := rb740) (sRem := mainStackRem m rstk)
    (rest := Cst16Ro pl ∗ ptsToUninit spF 56 ∗ ptsTo (spF + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
      ptsTo (spF + 0x40#64) .full (leBytes64 w40) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 w48) ∗ ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 w58) ∗ ptsToUninit (spF + 0x60#64) 24 ∗ CliCallOwn m.Block (spF + 0x78#64) .full call ∗
      ptsToUninit (spF + 0xb0#64) 264 ∗ ptsToUninit (spF + 0x1b8#64) 344 ∗ ptsToUninit (spF + 0x450#64) 48 ∗ rest)
    m.Block hcode hspF_al hst320 hs740 hx8_740 hv0_740 hsm740 fun rb7ac a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
      reaches_perm (hk rb7ac w40 w48 w58 a1 (a2.trans hx0_740) (a3.trans hx1_740) (a4.trans hx2_740) (a5.trans hx3_740) (a6.trans hx4_740)
        (a7.trans hx19_740) (a8.trans hx20_740) (a9.trans hx22_740) (a10.trans hx23_740) (a11.trans hx24_740) (a12.trans hx29_740) a13) (by sep_cancel))
    (by dsimp only [Cst16Ro]; sep_perm)

/-! ## 3. Stage `+0x5c8 .. +0x678` & Full Post-Parse Pipeline `+0x550 .. +0x7ac` -/

set_option maxHeartbeats 400000 in
private theorem main_step_5c8_to_678 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {cstrBufPtr inPtr : BitVec 64} (v : ValidCliArgv)
    {peerName origStdin : List (BitVec 8)} {peerDev : BitVec 8} {rawCoins? : Option (List (BitVec 8))}
    {pairs : List (BitVec 64 × List (BitVec 8))} {pa1 sa1 : Nat} {stdinBuf rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048) (hsp : rb.sp = rb0.sp - 1248#64)
    (h19 : rb.x19 = cstrBufPtr) (h24 : rb.x24 = BitVec.ofNat 64 pairs.length) (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hstdin_state : if validWithinStdinCap v origStdin = true then
        ∃ inCap : Nat, inCap ≤ STDIN_CAP ∧ rb.x23 = BitVec.ofNat 64 inCap ∧
          rb.x27 = BitVec.ofNat 64 (validEffInput v origStdin).length ∧ stdinBuf = RustVecU8Buf m.Block inCap inPtr (validEffInput v origStdin)
      else rb.x23 = -1#64 ∧ stdinBuf = emp)
    (hexit2 : (¬ ((rawCoins?.getD []).length ≤ FILE_CAP) ∨ validWithinStdinCap v origStdin = false) →
      ∀ (pa' sa' : Nat) (rb' : MachineRegs), pa1 - IO_CALL_PHYS ≤ pa' → sa1 - IO_CALL_SLOTS ≤ sa' → rb'.x0 = 2#64 →
        (m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ rest) ⊢ postRes rb')
    (hexit1 : (rawCoins?.getD []).length ≤ FILE_CAP → validWithinStdinCap v origStdin = true → validIsSend v = true → MAX_SEND_PLAINTEXT < origStdin.length →
      ∀ (pa' sa' : Nat) (cPtr : BitVec 64) (rb' : MachineRegs), pa1 - IO_CALL_PHYS ≤ pa' → sa1 - IO_CALL_SLOTS ≤ sa' → rb'.x0 = 1#64 →
        (m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr (rawCoins?.getD []) ∗ rest) ⊢ postRes rb')
    (hk678 : (rawCoins?.getD []).length ≤ FILE_CAP → validWithinStdinCap v origStdin = true → ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) →
      ∀ (inCap pa2 sa2 : Nat) (cPtr : BitVec 64) (rb678 : MachineRegs), inCap ≤ STDIN_CAP → pa1 - IO_CALL_PHYS ≤ pa2 → sa1 - IO_CALL_SLOTS ≤ sa2 →
        rb678.sp = rb0.sp - 1248#64 → rb678.x19 = cstrBufPtr → rb678.x23 = BitVec.ofNat 64 inCap →
        rb678.x24 = BitVec.ofNat 64 pairs.length → rb678.x27 = BitVec.ofNat 64 (validEffInput v origStdin).length →
        rb678.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb678 →
        Reaches onExit (pl.atomAddr mainAtom.id + 0x678#64)
          (ctx ∗ regsOwn rb678 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 inPtr) ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
            ParsedCallPost5c8 m.Block (rb0.sp - 1248#64) rb678 (v.toCallVal peerName peerDev) ∗
            RustVecU8Buf m.Block inCap inPtr (validEffInput v origStdin) ∗ CoinsState pl .discarded cPtr (rawCoins?.getD []) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb')) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x5c8#64)
      (ctx ∗ regsOwn rb ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 inPtr) ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 344 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1d0#64) 688 ∗
        readSavedFrame rb0 ∗ ParsedCallPost5c8 m.Block (rb0.sp - 1248#64) rb (v.toCallVal peerName peerDev) ∗
        stdinBuf ∗ CoinsGlobalsOwn pl 1#64 0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ rest ∗ CoinsSretPost m ((rb0.sp - 1248#64) + 0x1b8#64) rawCoins? pa1 sa1)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  obtain ⟨_, hspF_al, _, _, _⟩ := spF_props m rstk hsp0_al hsp0_bnd; set spF := rb0.sp - 1248#64; set coinsBs := rawCoins?.getD []
  have hx23_cases_lem : (rb.x23 = -1#64 ∧ stdinBuf = emp) ∨
      ∃ (inCap : Nat) (inBs : List (BitVec 8)), inCap < 2 ^ 63 ∧ rb.x23 = BitVec.ofNat 64 inCap ∧ stdinBuf = RustVecU8Buf m.Block inCap inPtr inBs := by
    by_cases hw : validWithinStdinCap v origStdin = true
    · simp only [hw, ↓reduceIte] at hstdin_state; rcases hstdin_state with ⟨inCap, hle, hx23, _, hsb⟩
      exact .inr ⟨inCap, validEffInput v origStdin, by unfold STDIN_CAP at hle; omega, hx23, hsb⟩
    · have hwf : validWithinStdinCap v origStdin = false := Bool.eq_false_iff.mpr hw
      simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hstdin_state; exact .inl hstdin_state
  dsimp only [CoinsSretPost]; by_cases hcf : (rawCoins?.getD []).length ≤ FILE_CAP
  · simp only [hcf, ↓reduceIte]; sym_open_inv as ⟨cCap, cPtr, pa2, sa2, hcc_le, hpa2, hsa2⟩
    have hcc63 : cCap < 2 ^ 63 := by unfold FILE_CAP at hcc_le; omega
    rw [show (spF + 0x1b8#64) + 16#64 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl]
    refine Reaches.mono_pre
      (P' := ctx ∗ regsOwn rb ∗ (ptsTo (spF + 0x1b8#64) .full (leBytes64 (BitVec.ofNat 64 cCap)) ∗
        ptsTo ((spF + 0x1b8#64) + 8#64) .full (leBytes64 cPtr) ∗ ptsTo (spF + 0x1c8#64) .full (leBytes64 (BitVec.ofNat 64 coinsBs.length)) ∗
        StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 64 ∗ ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗
        ptsToUninit (spF + 0x60#64) 344 ∗ ptsToUninit (spF + 0x1d0#64) 688 ∗ readSavedFrame rb0 ∗
        ParsedCallPost5c8 m.Block spF rb (v.toCallVal peerName peerDev) ∗ RustVecU8Buf m.Block cCap cPtr coinsBs ∗
        stdinBuf ∗ CoinsGlobalsOwn pl 1#64 0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest))
      (by dsimp only [ptsToU64]; sep_perm) ?_
    refine reaches_join_pair (spF + 0x1b8#64) ((spF + 0x1b8#64) + 8#64) (BitVec.ofNat 64 cCap) cPtr rfl (by sep_frame; exact Entails.rfl) ?_
    let rb_in : MachineRegs := { rb with sp := spF }
    have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp ⊢; rw [hsp]
    rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
    sym_steps 2; sym_branch hbr_c1
    · simp only [beq_iff_eq] at hbr_c1; exact absurd hbr_c1 (ofNat_add_one_ne_zero hcc63)
    · by_cases hw : validWithinStdinCap v origStdin = true
      · simp only [hw, ↓reduceIte] at hstdin_state; rcases hstdin_state with ⟨inCap, hinc_le, hx23_in, hx27_in, hsb⟩; subst hsb
        have hinc63 : inCap < 2 ^ 63 := by unfold STDIN_CAP at hinc_le; omega
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbD4 hrbD4 => ?_
        let rbD4' : MachineRegs := { rbD4 with
          sp := spF, x0 := cPtr, x1 := BitVec.ofNat 64 cCap, x23 := BitVec.ofNat 64 inCap, x27 := BitVec.ofNat 64 (validEffInput v origStdin).length }
        have hs_d4 : rbD4.sp = spF := by rw [hrbD4]
        have hx0_d4 : rbD4.x0 = cPtr := by rw [hrbD4]
        have hx1_d4 : rbD4.x1 = BitVec.ofNat 64 cCap := by rw [hrbD4]
        have hx23_d4 : rbD4.x23 = BitVec.ofNat 64 inCap := by rw [hrbD4]; exact hx23_in
        have hx27_d4 : rbD4.x27 = BitVec.ofNat 64 (validEffInput v origStdin).length := by rw [hrbD4]; exact hx27_in
        have heqD4 : rbD4 = rbD4' := by cases rbD4; dsimp only [rbD4'] at hs_d4 hx0_d4 hx1_d4 hx23_d4 hx27_d4 ⊢; rw [hs_d4, hx0_d4, hx1_d4, hx23_d4, hx27_d4]
        rw [show regsOwn rbD4 = regsOwn rbD4' from congrArg regsOwn heqD4]; clear heqD4; sym_steps 1; sym_branch hbr_in1
        · simp only [beq_iff_eq] at hbr_in1; exact absurd hbr_in1 (ofNat_add_one_ne_zero hinc63)
        · refine reaches_ent1 parsed_call_send_iff (by sep_frame; exact Entails.rfl) ?_
          refine Reaches.mono_pre (P' := ⌜rb.x25 = 0x8000000000000002#64 ↔ ∃ pn pd, v.toCallVal peerName peerDev = .send pn pd⌝ ∗ _)
            (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun hsend_iff => ?_)
          have hnext_al := deps.placement.coins.next_align; have hleft_al := deps.placement.coins.left_align; unfold CoinsGlobalsOwn ptsToU64
          refine Reaches.mono_pre (P' := ctx ∗ regsOwn _ ∗ StackBelow spF (mainStackRem m rstk) ∗
              ptsTo (spF + 0x1b8#64) .full (leBytes64 (BitVec.ofNat 64 cCap) ++ leBytes64 cPtr) ∗ ptsTo (spF + 0x1c8#64) .full (leBytes64 (BitVec.ofNat 64 coinsBs.length)) ∗
              ptsTo (pl.atomAddr nextGlobalAtom.id) .full (leBytes64 1#64) ∗ ptsTo (pl.atomAddr leftGlobalAtom.id) .full (leBytes64 0#64) ∗
              ptsToUninit spF 64 ∗ ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗ ptsToUninit (spF + 0x60#64) 344 ∗ ptsToUninit (spF + 0x1d0#64) 688 ∗
              readSavedFrame rb0 ∗ ParsedCallPost5c8 m.Block spF rb (v.toCallVal peerName peerDev) ∗ RustVecU8Buf m.Block cCap cPtr coinsBs ∗
              RustVecU8Buf m.Block inCap inPtr (validEffInput v origStdin) ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest) (by sep_cancel) ?_
          sym_steps 8
          refine reaches_bupd_focus (rustVecU8Buf_leak_persist pl m.Block (cap := cCap) (ptr := cPtr) (bs := coinsBs) hcc63)
            (by unfold CoinsGlobalsOwn ptsToU64; sep_frame; exact Entails.rfl) (by sep_frame; exact Entails.rfl) ?_
          refine reaches_forget_coins24 spF (BitVec.ofNat 64 cCap) cPtr (BitVec.ofNat 64 coinsBs.length) (by sep_frame; exact Entails.rfl) ?_
          sym_branch hbr_ne_send
          · have hns : ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) := by
              rintro ⟨hvs, _⟩; cases v <;> try cases hvs
              have hx25_s : rb.x25 = 0x8000000000000002#64 := hsend_iff.mpr ⟨peerName, peerDev, rfl⟩
              have hrbD4_25 : rbD4.x25 = rb.x25 := by rw [hrbD4]
              rw [hrbD4_25, hx25_s] at hbr_ne_send; simp at hbr_ne_send
            refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb678 hrb678 => ?_
            rw [parsedCallPost5c8_congr (block := m.Block) (spF := spF) (r1 := rb) (r2 := rb678)
              (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4])]
            exact reaches_perm (hk678 hcf hw hns inCap pa2 sa2 cPtr rb678 hinc_le hpa2 hsa2
              (by rw [hrb678]) (by rw [hrb678, hrbD4]; exact h19) (by rw [hrb678]) (by rw [hrb678, hrbD4]; exact h24)
              (by rw [hrb678]) (by rw [hrb678, hrbD4]; exact h29) (by rw [hrb678, hrbD4]; exact hsimd)) (by sep_perm)
          · have hx25_eq : rb.x25 = 0x8000000000000002#64 := by
              have h := bne_eq_false_iff_eq.mp hbr_ne_send; have hrbD4_25 : rbD4.x25 = rb.x25 := by rw [hrbD4]
              rwa [hrbD4_25] at h
            obtain ⟨pn, pd, hcv⟩ := hsend_iff.mp hx25_eq
            cases v with
            | init _ _ => cases hcv
            | recv _ => cases hcv
            | send addrStr =>
              dsimp only [ValidCliArgv.toCallVal] at hcv; injection hcv with hpn hpd; subst hpn hpd
              have hin_le : origStdin.length ≤ STDIN_CAP := by simpa [validWithinStdinCap] using hw
              sym_steps 3; sym_branch hbr_ls
              · have hle_max : origStdin.length ≤ MAX_SEND_PLAINTEXT := by
                  simp only [decide_eq_true_eq, BitVec.le_def, validEffInput] at hbr_ls
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STDIN_CAP at hin_le; omega)] at hbr_ls
                  exact Nat.le_trans hbr_ls (by decide)
                refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb678 hrb678 => ?_
                rw [parsedCallPost5c8_congr (block := m.Block) (spF := spF) (r1 := rb) (r2 := rb678)
                  (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4]) (by rw [hrb678, hrbD4])]
                exact reaches_perm (hk678 hcf hw (fun ⟨_, hg⟩ => by omega) inCap pa2 sa2 cPtr rb678 hinc_le hpa2 hsa2
                  (by rw [hrb678]) (by rw [hrb678, hrbD4]; exact h19) (by rw [hrb678]) (by rw [hrb678, hrbD4]; exact h24)
                  (by rw [hrb678]) (by rw [hrb678, hrbD4]; exact h29) (by rw [hrb678, hrbD4]; exact hsimd)) (by sep_perm)
              · have hgt_max : MAX_SEND_PLAINTEXT < origStdin.length := by
                  simp only [decide_eq_false_iff_not, BitVec.le_def, validEffInput] at hbr_ls
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold STDIN_CAP at hin_le; omega)] at hbr_ls
                  exact Nat.lt_of_not_ge fun hle => hbr_ls (Nat.le_trans hle (by decide))
                dsimp only [ValidCliArgv.toCallVal, ParsedCallPost5c8, validEffInput]
                sym_open_inv as ⟨nameCap, namePtr, devWord, _, hnc63, hx20_rb, hx22_rb, _⟩
                refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb610 hrb610 => ?_
                exact reaches_perm (main_send_over1m_at_610 (rb := rb610) (cstrBufPtr := cstrBufPtr) (namePtr := namePtr)
                  (devWord := devWord) (stdinPtr := inPtr) (nameCap := nameCap) (stdinCap := inCap) (pa := pa2) (sa := sa2)
                  (peerName := peerName) (stdinBs := origStdin) (pairs := pairs) (rest := CoinsState pl .discarded cPtr coinsBs ∗ rest)
                  deps hsp0_al hsp0_bnd hne hn_le hnc63 hinc63 (by rw [hrb610]) (by rw [hrb610, hrbD4]; exact h19)
                  (by rw [hrb610, hrbD4]; exact hx20_rb) (by rw [hrb610, hrbD4]; exact hx22_rb) (by rw [hrb610])
                  (by rw [hrb610, hrbD4]; exact h24) (by rw [hrb610, hrbD4]; exact hsimd)
                  (fun pa' rb' hle hr0 => hexit1 hcf hw rfl hgt_max pa' sa2 cPtr rb' (Nat.le_trans hpa2 hle) hsa2 hr0)) (by sep_perm)
      · have hwf : validWithinStdinCap v origStdin = false := Bool.eq_false_iff.mpr hw
        simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hstdin_state; rcases hstdin_state with ⟨hx23_m1, hsb⟩
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rbD4 hrbD4 => ?_
        let rbD4' : MachineRegs := { rbD4 with sp := spF, x0 := cPtr, x1 := BitVec.ofNat 64 cCap, x23 := -1#64 }
        have hs_d4 : rbD4.sp = spF := by rw [hrbD4]
        have hx0_d4 : rbD4.x0 = cPtr := by rw [hrbD4]
        have hx1_d4 : rbD4.x1 = BitVec.ofNat 64 cCap := by rw [hrbD4]
        have hx23_d4 : rbD4.x23 = -1#64 := by rw [hrbD4]; exact hx23_m1
        have heqD4 : rbD4 = rbD4' := by cases rbD4; dsimp only [rbD4'] at hs_d4 hx0_d4 hx1_d4 hx23_d4 ⊢; rw [hs_d4, hx0_d4, hx1_d4, hx23_d4]
        rw [show regsOwn rbD4 = regsOwn rbD4' from congrArg regsOwn heqD4]; clear heqD4
        sym_steps 1; sym_branch hbr_in1
        refine reaches_forget_coins24 spF (BitVec.ofNat 64 cCap) cPtr (BitVec.ofNat 64 coinsBs.length) (by sep_frame; exact Entails.rfl) ?_
        refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb624 hrb624 => ?_
        rw [parsedCallPost5c8_congr (block := m.Block) (spF := spF) (r1 := rb) (r2 := rb624)
          (by rw [hrb624, hrbD4]) (by rw [hrb624, hrbD4]) (by rw [hrb624, hrbD4]) (by rw [hrb624, hrbD4]) (by rw [hrb624, hrbD4])]
        exact reaches_perm (main_cleanup_at_624 (rb := rb624) (cstrBufPtr := cstrBufPtr) (stdinSlot := inPtr)
          (call := v.toCallVal peerName peerDev) (pairs := pairs) (pa := pa2) (sa := sa2)
          (coinsBuf := RustVecU8Buf m.Block cCap cPtr coinsBs) (stdinBuf := stdinBuf) (rest := CoinsGlobalsOwn pl 1#64 0 ∗ rest)
          deps hsp0_al hsp0_bnd hne hn_le (by rw [hrb624]) (by rw [hrb624, hrbD4]; exact h19) (by rw [hrb624, hrbD4]; exact h24)
          (by rw [hrb624, hrbD4]; exact hsimd) (.inr ⟨cCap, cPtr, coinsBs, hcc63, by rw [hrb624], by rw [hrb624], rfl⟩)
          (.inl ⟨by rw [hrb624], hsb⟩) (fun pa' rb' hle hr0 => hexit2 (.inr hwf) pa' sa2 rb' (Nat.le_trans hpa2 hle) hsa2 hr0)) (by sep_perm)
  · simp only [hcf, ↓reduceIte]; sym_open_inv as ⟨pa2, sa2, hpa2, hsa2⟩
    rw [show (spF + 0x1b8#64) + 8#64 = spF + 0x1c0#64 by rw [BitVec.add_assoc]; rfl,
        AtomSep.ptsToUninit_add (addr := spF + 0x1c0#64) (m := 8) (n := 8) (by decide),
        show (spF + 0x1c0#64) + 8#64 = spF + 0x1c8#64 by rw [BitVec.add_assoc]; rfl]
    refine reaches_materialize_u64 (spF + 0x1c0#64) (by sep_frame; exact Entails.rfl) fun w1c0 => ?_
    refine reaches_materialize_u64 (spF + 0x1c8#64) (by sep_frame; exact Entails.rfl) fun w1c8 => ?_
    refine Reaches.mono_pre (P' := ctx ∗ regsOwn rb ∗ (ptsTo (spF + 0x1b8#64) .full (leBytes64 (-1#64)) ∗
        ptsTo (spF + 0x1c0#64) .full (leBytes64 w1c0) ∗ ptsTo (spF + 0x1c8#64) .full (leBytes64 w1c8) ∗
        StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 64 ∗ ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗
        ptsToUninit (spF + 0x60#64) 344 ∗ ptsToUninit (spF + 0x1d0#64) 688 ∗ readSavedFrame rb0 ∗
        ParsedCallPost5c8 m.Block spF rb (v.toCallVal peerName peerDev) ∗ stdinBuf ∗
        CoinsGlobalsOwn pl 1#64 0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa2 sa2 ∗ rest)) (by dsimp only [ptsToU64]; sep_perm) ?_
    refine reaches_join_pair (spF + 0x1b8#64) (spF + 0x1c0#64) (-1#64) w1c0 (by rw [BitVec.add_assoc]; rfl) (by sep_frame; exact Entails.rfl) ?_
    let rb_in : MachineRegs := { rb with sp := spF }
    have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp ⊢; rw [hsp]
    rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq; sym_steps 2; sym_branch hbr_c1
    refine reaches_forget_coins24 spF (-1#64) w1c0 w1c8 (by sep_frame; exact Entails.rfl) ?_
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb624 hrb624 => ?_
    rw [parsedCallPost5c8_congr (block := m.Block) (spF := spF) (r1 := rb) (r2 := rb624) (by rw [hrb624]) (by rw [hrb624]) (by rw [hrb624]) (by rw [hrb624]) (by rw [hrb624])]
    have hx23_624 : (rb624.x23 = -1#64 ∧ stdinBuf = emp) ∨ ∃ (inCap : Nat) (inBs : List (BitVec 8)),
        inCap < 2 ^ 63 ∧ rb624.x23 = BitVec.ofNat 64 inCap ∧ stdinBuf = RustVecU8Buf m.Block inCap inPtr inBs := by
      have h23_eq : rb624.x23 = rb.x23 := by rw [hrb624]
      rwa [h23_eq]
    exact reaches_perm (main_cleanup_at_624 (rb := rb624) (cstrBufPtr := cstrBufPtr) (stdinSlot := inPtr) (call := v.toCallVal peerName peerDev)
      (pairs := pairs) (pa := pa2) (sa := sa2) (coinsBuf := emp) (stdinBuf := stdinBuf) (rest := CoinsGlobalsOwn pl 1#64 0 ∗ rest)
      deps hsp0_al hsp0_bnd hne hn_le (by rw [hrb624]) (by rw [hrb624]; exact h19) (by rw [hrb624]; exact h24) (by rw [hrb624]; exact hsimd)
      (.inl ⟨by rw [hrb624]; rfl, rfl⟩) hx23_624 (fun pa' rb' hle hr0 => hexit2 (.inl hcf) pa' sa2 rb' (Nat.le_trans hpa2 hle) hsa2 hr0)) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem step_568_to_5b0 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {spF : BitVec 64} {nameCap sRem : Nat} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded mainAtom pl) (hspF_al : spF.toNat % 16 = 0) (hnc63 : nameCap < 2 ^ 63)
    (hsp : rb.sp = spF) (hx25 : rb.x25 = BitVec.ofNat 64 nameCap) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ rb5b0 : MachineRegs, rb5b0.sp = spF → rb5b0.x19 = rb.x19 → rb5b0.x20 = 1#64 → rb5b0.x21 = rb.x21 →
      rb5b0.x22 = rb.x22 → rb5b0.x23 = 0#64 → rb5b0.x24 = rb.x24 → rb5b0.x25 = rb.x25 → rb5b0.x26 = rb.x26 →
      rb5b0.x27 = 0#64 → rb5b0.x28 = rb.x28 → rb5b0.x29 = rb.x29 → MainSimdPreserved rb0 rb5b0 →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x5b0#64)
        (ctx ∗ regsOwn rb5b0 ∗ StackBelow spF sRem ∗ ptsToUninit spF 64 ∗
          ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗ ptsToUninit (spF + 0x60#64) 1056 ∗ rest) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x568#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF sRem ∗ ptsToUninit spF 64 ∗
        ptsToUninit (spF + 0x50#64) 8 ∗ ptsToUninit (spF + 0x60#64) 1056 ∗ rest) post := by
  have hmsb_f : (BitVec.ofNat 64 nameCap).msb = false := by have h := msb_ofNat_false_of_lt hnc63; rwa [BitVec.sub_zero] at h
  let rb_in : MachineRegs := { rb with sp := spF, x25 := BitVec.ofNat 64 nameCap }
  have hrb_eq : rb = rb_in := by cases rb; dsimp only [rb_in] at hsp hx25 ⊢; rw [hsp, hx25]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  rw [split_1056_stdin24 spF, AtomSep.ptsToUninit_add (addr := spF + 0x60#64) (m := 16) (n := 8) (by decide), show (spF + 0x60#64) + 16#64 = spF + 0x70#64 by rw [BitVec.add_assoc]; rfl]
  sym_steps 4; sym_branch hbr_hi; sym_steps 8
  refine reaches_forget_stdin24 spF 0#64 1#64 0#64 (by sep_frame; exact Entails.rfl) ?_
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb5b0 hrb5b0 => ?_
  exact reaches_perm (hk rb5b0 (by rw [hrb5b0]) (by rw [hrb5b0]) (by rw [hrb5b0]) (by rw [hrb5b0])
    (by rw [hrb5b0]) (by rw [hrb5b0]) (by rw [hrb5b0]) (by rw [hrb5b0]; exact hx25.symm) (by rw [hrb5b0])
    (by rw [hrb5b0]) (by rw [hrb5b0]) (by rw [hrb5b0]) (by rw [hrb5b0]; exact hsimd)) (by sep_perm)

set_option maxHeartbeats 400000 in
private theorem step_5b0_init {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb : MachineRegs} {spF cstrBufPtr namePtr bundlePtr devWord : BitVec 64} {nameCap bundleCap pairsLen pa0 sa0 : Nat}
    {peerName bundleBs : List (BitVec 8)} {peerDev : BitVec 8}
    {entries : FsPath → Option FsEntry} {rawCoins? : Option (List (BitVec 8))} {rest : SepProp} {post : BitVec 64 → SepProp}
    (hspF_al : spF.toNat % 16 = 0) (hspF_ge : 16384 ≤ spF.toNat) (hspF_bnd : spF.toNat + 1152 ≤ 2 ^ 64)
    (hphys : 2 * IO_CALL_PHYS ≤ pa0) (hslots : 2 * IO_CALL_SLOTS ≤ sa0)
    (hcoins_ent : entries (normalizePath (cStringOfBytes coinsPathBytes)) = rawCoins?.map FsEntry.file)
    (htr : devWord.truncate 8 = peerDev) (hnc63 : nameCap < 2 ^ 63) (hbc63 : bundleCap < 2 ^ 63)
    (hsp : rb.sp = spF) (h19 : rb.x19 = cstrBufPtr) (hx20 : rb.x20 = 1#64)
    (hx21 : rb.x21 = BitVec.zeroExtend 64 (BitVec.truncate 32 bundlePtr)) (hx22 : rb.x22 = BitVec.ofNat 64 peerName.length)
    (hx23 : rb.x23 = 0#64) (h24 : rb.x24 = BitVec.ofNat 64 pairsLen) (hx25 : rb.x25 = BitVec.ofNat 64 nameCap)
    (hx26 : rb.x26 = BitVec.ofNat 64 bundleBs.length) (hx27 : rb.x27 = 0#64) (hx28 : rb.x28 = bundlePtr &&& 0xffffffff00000000#64)
    (h29 : rb.x29 = rb0.sp - 96#64) (hsimd : MainSimdPreserved rb0 rb)
    (hk : ∀ (rb5c8 : MachineRegs), rb5c8.sp = spF → rb5c8.x19 = cstrBufPtr → rb5c8.x23 = 0#64 →
      rb5c8.x24 = BitVec.ofNat 64 pairsLen → rb5c8.x27 = 0#64 → rb5c8.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb5c8 →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x5c8#64)
        (ctx ∗ regsOwn rb5c8 ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 64 ∗
          ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗ ptsToUninit (spF + 0x60#64) 344 ∗
          ptsToUninit (spF + 0x1d0#64) 688 ∗ ParsedCallPost5c8 m.Block spF rb5c8 (.init peerName peerDev bundleBs) ∗
          RustVecU8Buf m.Block 0 1#64 [] ∗ openatCap ∗ fsEntries .full entries ∗ rest ∗ CoinsSretPost m (spF + 0x1b8#64) rawCoins? pa0 sa0) post) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x5b0#64)
      (ctx ∗ regsOwn rb ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 64 ∗
        ptsToU64 (spF + 0x40#64) .full devWord ∗ ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 bundleCap) ∗
        ptsTo (spF + 0x50#64) .full (leBytes64 1#64) ∗ ptsToU64 (spF + 0x58#64) .full namePtr ∗
        ptsToUninit (spF + 0x60#64) 1056 ∗ VecHeapOwn m.Block nameCap namePtr peerName ∗ VecHeapOwn m.Block bundleCap bundlePtr bundleBs ∗
        openatCap ∗ fsEntries .full entries ∗ m.Heap pa0 sa0 ∗ rest) post := by
  have hrm := cliAllLoadedCtx_to_mainCore deps.loadedCtx
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hio_ctx : ctx ⊢ IoLoadedCtx pl := Entails.trans hrm (by unfold CliMainCoreLoadedCtx; sep_cancel)
  have hcoins := rodata_extract lanon_003f00a79e91920624d59726495b7b90_97Atom coinsPathBytes (Entails.trans hrm (by unfold CliMainCoreLoadedCtx CliMainDataCtx CliMainDataCtxPart2; sep_cancel))
  have hven_5c4 := deps.placement.hrm.no_veneers mainAtom.id 0x5c4
  refine reaches_add_ro (P := (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id).toNat + 5 ≤ 2 ^ 64) hcoins.1 hcoins.2 fun hcp_bnd => ?_
  obtain ⟨hsb8_nz, hsb8_al, hsb8_bnd⟩ := spF_off_props 0x1b8 24 hspF_al hspF_ge hspF_bnd
  let rb_in : MachineRegs := { rb with
    sp := spF, x19 := cstrBufPtr, x20 := 1#64, x21 := BitVec.zeroExtend 64 (BitVec.truncate 32 bundlePtr),
    x22 := BitVec.ofNat 64 peerName.length, x23 := 0#64, x24 := BitVec.ofNat 64 pairsLen, x25 := BitVec.ofNat 64 nameCap,
    x26 := BitVec.ofNat 64 bundleBs.length, x27 := 0#64, x28 := bundlePtr &&& 0xffffffff00000000#64, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb = rb_in := by
    cases rb; dsimp only [rb_in] at hsp h19 hx20 hx21 hx22 hx23 h24 hx25 hx26 hx27 hx28 h29 ⊢
    rw [hsp, h19, hx20, hx21, hx22, hx23, h24, hx25, hx26, hx27, hx28, h29]
  rw [show regsOwn rb = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq hsp h19 hx20 hx21 hx22 hx23 h24 hx25 hx26 hx27 hx28 h29; unfold ptsToU64
  have hs_rf_stk : 8432 + max m.mallocStackNeed (max m.reallocStackNeed m.freeStackNeed) ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
  rw [split_1056_coins spF]; sym_steps 5
  have hp0 : IO_CALL_PHYS ≤ pa0 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) hphys
  have hs0 : IO_CALL_SLOTS ≤ sa0 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by decide)) hslots
  have hcode_c : (ctx ∗ ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes) ⊢ CodeAtomLoaded mainAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  sym_call (AtomSep.AbiCallOk.mono_ctx (sepConj_elim_left ctx (ptsTo (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .discarded coinsPathBytes)) (read_file_coins_sym_ok m (spF + 0x1b8#64) (pl.atomAddr lanon_003f00a79e91920624d59726495b7b90_97Atom.id) .full entries rawCoins? pa0 sa0 deps.placement.io hio_ctx deps.mallocCtx))
  have hsm_rf := mainSimdPreserved_step hsimd hcs; clear hcs
  refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb5c8 hrb5c8 => ?_
  have hpack_post : (ptsTo (spF + 0x40#64) .full (leBytes64 devWord) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 (BitVec.ofNat 64 bundleCap)) ∗
      ptsTo (spF + 0x58#64) .full (leBytes64 namePtr) ∗ VecHeapOwn m.Block nameCap namePtr peerName ∗ VecHeapOwn m.Block bundleCap bundlePtr bundleBs) ⊢
      ParsedCallPost5c8 m.Block spF rb5c8 (.init peerName peerDev bundleBs) ∗ RustVecU8Buf m.Block 0 1#64 [] := by
    unfold ParsedCallPost5c8 RustVecU8Buf; simp only [↓reduceIte]; (conv_rhs => rw [AtomSep.sepConj_comm]); refine pure_sepConj_intro_left ⟨trivial, by decide⟩ ?_
    refine Entails.trans ?_ (sepExists_intro _ nameCap); refine Entails.trans ?_ (sepExists_intro _ bundleCap)
    refine Entails.trans ?_ (sepExists_intro _ namePtr); refine Entails.trans ?_ (sepExists_intro _ bundlePtr); refine Entails.trans ?_ (sepExists_intro _ devWord)
    exact pure_sepConj_intro_left ⟨htr, hnc63, hbc63, by rw [hrb5c8],
      (congrArg MachineRegs.x21 hrb5c8).trans (orr_hi32_lo32 bundlePtr),
      by rw [hrb5c8], by rw [hrb5c8], by rw [hrb5c8]⟩ Entails.rfl
  refine reaches_ent1 hpack_post (by sep_frame; exact Entails.rfl) ?_
  exact reaches_perm (hk rb5c8 (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]) (by rw [hrb5c8]; exact hsm_rf))
    (by dsimp only [CoinsSretPost, Option.getD]; simp only [BitVec.add_assoc]; sep_cancel)

set_option maxHeartbeats 400000 in
/-- Executes `mainAtom + 0x550 .. +0x7ac`, either exiting early (`2` on over-cap `coins`/`stdin`,
`1` on `send > 1_000_000`) or arriving at the `libsignal_cli::run` call site `+0x7ac` with
`CliCallOwn` at `spF + 0x78` and `StoresOwn ... {}` at `spF + 0x310`. -/
theorem main_post_parse_to_7ac {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    {rd re rp rs rstk abortEnv} (deps : MainCalleeDeps onExit pl ctx m rd re rp rs rstk abortEnv)
    {rb0 rb550 : MachineRegs} {cstrBufPtr strBufPtr : BitVec 64} {strCap pa0 sa0 : Nat}
    (v : ValidCliArgv) {peerName origStdin : List (BitVec 8)} {peerDev : BitVec 8}
    {entries : FsPath → Option FsEntry} {rawCoins? : Option (List (BitVec 8))}
    {pairs : List (BitVec 64 × List (BitVec 8))} {rest : SepProp} {postRes : MachineRegs → SepProp}
    (hsp0_al : rb0.sp.toNat % 16 = 0) (hsp0_bnd : mainStackNeed m rstk ≤ rb0.sp.toNat)
    (hne : 1 ≤ pairs.length) (hn_le : pairs.length ≤ 2048)
    (hphys : 2 * IO_CALL_PHYS ≤ pa0) (hslots : 2 * IO_CALL_SLOTS ≤ sa0)
    (hcoins_ent : entries (normalizePath (cStringOfBytes coinsPathBytes)) = rawCoins?.map FsEntry.file)
    (hsp : rb550.sp = rb0.sp - 1248#64) (h29 : rb550.x29 = rb0.sp - 96#64) (h19 : rb550.x19 = cstrBufPtr)
    (h20 : rb550.x20 = strBufPtr) (h23 : rb550.x23 = BitVec.ofNat 64 strCap)
    (h24 : rb550.x24 = BitVec.ofNat 64 pairs.length) (hsimd : MainSimdPreserved rb0 rb550)
    (hexit2 : (¬ ((rawCoins?.getD []).length ≤ FILE_CAP) ∨ validWithinStdinCap v origStdin = false) →
      ∀ (pa' sa' : Nat) (rb' : MachineRegs),
        pa0 - 2 * IO_CALL_PHYS ≤ pa' → sa0 - 2 * IO_CALL_SLOTS ≤ sa' → rb'.x0 = 2#64 →
        (m.Heap pa' sa' ∗ CoinsGlobalsOwn pl 1#64 0 ∗ openatCap ∗ fsEntries .full entries ∗ rest) ⊢ postRes rb')
    (hexit1 : (rawCoins?.getD []).length ≤ FILE_CAP → validWithinStdinCap v origStdin = true →
      validIsSend v = true → MAX_SEND_PLAINTEXT < origStdin.length →
      ∀ (pa' sa' : Nat) (cPtr : BitVec 64) (rb' : MachineRegs),
        pa0 - 2 * IO_CALL_PHYS ≤ pa' → sa0 - 2 * IO_CALL_SLOTS ≤ sa' → rb'.x0 = 1#64 →
        (m.Heap pa' sa' ∗ CoinsState pl .discarded cPtr (rawCoins?.getD []) ∗ openatCap ∗ fsEntries .full entries ∗ rest) ⊢ postRes rb')
    (hk7ac : (rawCoins?.getD []).length ≤ FILE_CAP → validWithinStdinCap v origStdin = true →
      ¬ (validIsSend v = true ∧ MAX_SEND_PLAINTEXT < origStdin.length) →
      ∀ (inCap pa2 sa2 : Nat) (inPtr cPtr w40 w48 w58 : BitVec 64) (rb7ac : MachineRegs),
        inCap ≤ STDIN_CAP → pa0 - 2 * IO_CALL_PHYS ≤ pa2 → sa0 - 2 * IO_CALL_SLOTS ≤ sa2 →
        rb7ac.sp = rb0.sp - 1248#64 → rb7ac.x0 = (rb0.sp - 1248#64) + 0x1b8#64 → rb7ac.x1 = (rb0.sp - 1248#64) + 0x78#64 →
        rb7ac.x2 = (rb0.sp - 1248#64) + 0x310#64 → rb7ac.x3 = inPtr → rb7ac.x4 = BitVec.ofNat 64 (validEffInput v origStdin).length →
        rb7ac.x19 = cstrBufPtr → rb7ac.x20 = (rb0.sp - 1248#64) + 0x310#64 → rb7ac.x22 = (rb0.sp - 1248#64) + 0x310#64 →
        rb7ac.x23 = (rb0.sp - 1248#64) + 0x78#64 → rb7ac.x24 = BitVec.ofNat 64 pairs.length → rb7ac.x29 = rb0.sp - 96#64 →
        MainSimdPreserved rb0 rb7ac →
        Reaches onExit (pl.atomAddr mainAtom.id + 0x7ac#64)
          (ctx ∗ regsOwn rb7ac ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
            ptsToUninit (rb0.sp - 1248#64) 56 ∗ ptsTo ((rb0.sp - 1248#64) + 0x38#64) .full (leBytes64 (BitVec.ofNat 64 inCap)) ∗
            ptsTo ((rb0.sp - 1248#64) + 0x40#64) .full (leBytes64 w40) ∗ ptsTo ((rb0.sp - 1248#64) + 0x48#64) .full (leBytes64 w48) ∗
            ptsTo ((rb0.sp - 1248#64) + 0x50#64) .full (leBytes64 inPtr) ∗ ptsTo ((rb0.sp - 1248#64) + 0x58#64) .full (leBytes64 w58) ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 24 ∗ CliCallOwn m.Block ((rb0.sp - 1248#64) + 0x78#64) .full (v.toCallVal peerName peerDev) ∗
            ptsToUninit ((rb0.sp - 1248#64) + 0xb0#64) 264 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x1b8#64) 344 ∗
            StoresOwn pl m.Block ((rb0.sp - 1248#64) + 0x310#64) .full {} ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x450#64) 48 ∗
            readSavedFrame rb0 ∗ RustVecU8Buf m.Block inCap inPtr (validEffInput v origStdin) ∗
            CoinsState pl .discarded cPtr (rawCoins?.getD []) ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗
            openatCap ∗ fsEntries .full entries ∗ m.Heap pa2 sa2 ∗ rest)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb')) :
    Reaches onExit (pl.atomAddr mainAtom.id + 0x550#64)
      (ctx ∗ regsOwn rb550 ∗ StackBelow (rb0.sp - 1248#64) (mainStackRem m rstk) ∗
        ptsToUninit (rb0.sp - 1248#64) 64 ∗ ptsToUninit ((rb0.sp - 1248#64) + 0x50#64) 8 ∗
        ptsToUninit ((rb0.sp - 1248#64) + 0x60#64) 1056 ∗ readSavedFrame rb0 ∗
        ParsedCallAt550 m.Block (rb0.sp - 1248#64) rb550 (v.toCallVal peerName peerDev) ∗
        MainCstrBufOwn m.Block cstrBufPtr pairs ∗ MainStrVecOwn m.Block strCap strBufPtr pairs ∗
        CoinsGlobalsOwn pl 1#64 0 ∗ stdinStream origStdin ∗ fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa0 sa0 ∗ rest)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' =>
        ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
  have hcode : ctx ⊢ CodeAtomLoaded mainAtom pl := deps.mainCode
  have hven_564 := deps.placement.hrm.no_veneers mainAtom.id 0x564
  obtain ⟨_, hspF_al, hspF_ge, _, hspF_bnd⟩ := spF_props m rstk hsp0_al hsp0_bnd; set spF := rb0.sp - 1248#64
  have hchain : ∀ (rb5c8 : MachineRegs) (inPtr : BitVec 64) (pa1 sa1 : Nat) (stdinBuf : SepProp),
      pa0 - IO_CALL_PHYS ≤ pa1 → sa0 - IO_CALL_SLOTS ≤ sa1 → rb5c8.sp = spF → rb5c8.x19 = cstrBufPtr →
      rb5c8.x24 = BitVec.ofNat 64 pairs.length → rb5c8.x29 = rb0.sp - 96#64 → MainSimdPreserved rb0 rb5c8 →
      (if validWithinStdinCap v origStdin = true then
        ∃ inCap : Nat, inCap ≤ STDIN_CAP ∧ rb5c8.x23 = BitVec.ofNat 64 inCap ∧
          rb5c8.x27 = BitVec.ofNat 64 (validEffInput v origStdin).length ∧ stdinBuf = RustVecU8Buf m.Block inCap inPtr (validEffInput v origStdin)
       else rb5c8.x23 = -1#64 ∧ stdinBuf = emp) →
      Reaches onExit (pl.atomAddr mainAtom.id + 0x5c8#64)
        (ctx ∗ regsOwn rb5c8 ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 64 ∗ ptsTo (spF + 0x50#64) .full (leBytes64 inPtr) ∗
          ptsToUninit (spF + 0x60#64) 344 ∗ ptsToUninit (spF + 0x1d0#64) 688 ∗ readSavedFrame rb0 ∗
          ParsedCallPost5c8 m.Block spF rb5c8 (v.toCallVal peerName peerDev) ∗ stdinBuf ∗ CoinsGlobalsOwn pl 1#64 0 ∗
          MainCstrBufOwn m.Block cstrBufPtr pairs ∗ (openatCap ∗ fsEntries .full entries ∗ rest) ∗ CoinsSretPost m (spF + 0x1b8#64) rawCoins? pa1 sa1)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
    intro rb5c8 inPtr pa1 sa1 stdinBuf hpa1 hsa1 hs5 h19_5 h24_5 h29_5 hsm5 hst5
    exact main_step_5c8_to_678 deps v hsp0_al hsp0_bnd hne hn_le hs5 h19_5 h24_5 h29_5 hsm5 hst5
      (fun h2 pa' sa' rb' hp' hs' hr0 => hexit2 h2 pa' sa' rb' (by omega) (by omega) hr0)
      (fun h1 h2 h3 h4 pa' sa' cp rb' hp' hs' hr0 => hexit1 h1 h2 h3 h4 pa' sa' cp rb' (by omega) (by omega) hr0)
      (fun h1 h2 h3 inCap pa2 sa2 cp rb678 hic hp2 hs2 hs6 h19_6 h23_6 h24_6 h27_6 h29_6 hsm6 =>
        reaches_perm (main_step_678_to_7ac deps (v.toCallVal peerName peerDev)
          (rest := readSavedFrame rb0 ∗ RustVecU8Buf m.Block inCap inPtr (validEffInput v origStdin) ∗ CoinsState pl .discarded cp (rawCoins?.getD []) ∗
            MainCstrBufOwn m.Block cstrBufPtr pairs ∗ m.Heap pa2 sa2 ∗ openatCap ∗ fsEntries .full entries ∗ rest)
          hsp0_al hsp0_bnd hs6 h19_6 h23_6 h24_6 h27_6 h29_6 hsm6
          fun rb7ac w40 w48 w58 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 =>
            reaches_perm (hk7ac h1 h2 h3 inCap pa2 sa2 inPtr cp w40 w48 w58 rb7ac hic (by omega) (by omega) a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13) (by sep_perm)) (by sep_perm))
  have hne_emp : pairs.isEmpty = false := by cases pairs with | nil => simp at hne | cons _ _ => rfl
  refine reaches_bupd_focus (mainStrVecOwn_dealloc m.Block hne_emp) (by sep_frame; exact Entails.rfl)
    (postTarget := ⌜strBufPtr ≠ 0#64 ∧ 4 ≤ strCap ∧ strCap ≤ 4096⌝ ∗ (ptsToUninit strBufPtr (16 * strCap) ∗ m.Block strBufPtr (16 * strCap) ∗ _))
    (by sep_frame; exact Entails.rfl) (Reaches.pure_left fun ⟨hstr_nz, hcap4, hcap4096⟩ => ?_)
  let rb_in : MachineRegs := { rb550 with
    sp := spF, x19 := cstrBufPtr, x20 := strBufPtr, x23 := BitVec.ofNat 64 strCap, x24 := BitVec.ofNat 64 pairs.length, x29 := rb0.sp - 96#64 }
  have hrb_eq : rb550 = rb_in := by cases rb550; dsimp only [rb_in] at hsp h19 h20 h23 h24 h29 ⊢; rw [hsp, h19, h20, h23, h24, h29]
  rw [show regsOwn rb550 = regsOwn rb_in from congrArg regsOwn hrb_eq]; clear hrb_eq
  sym_steps 1; sym_branch hbr_sc0
  · exact absurd ((ofNat64_eq_zero_iff (by omega)).mp hbr_sc0) (by omega)
  · have hfree_stk : m.freeStackNeed ≤ mainStackRem m rstk := by dsimp [mainStackRem]; omega
    sym_steps 3; rw [lsl4_cap hcap4096]
    sym_call (dealloc_no_refund_in_runtime_ctx m strBufPtr (16 * strCap) pa0 sa0 deps.placement.storesDrop deps.runtimeCtx deps.mallocCtx)
    have hsm68 := mainSimdPreserved_step hsimd hcs; clear hcs
    refine reaches_inspect_any (by sep_frame; exact Entails.rfl) fun rb68 hrb68 => ?_
    have hsr_common : ∀ (tag x25Val : BitVec 64), ((tag = 2#64 ∧ x25Val = 0x8000000000000002#64) ∨ (tag = 3#64 ∧ x25Val = 0x8000000000000003#64)) →
        (∀ r : MachineRegs, r.x20 = tag → r.x25 = x25Val → ∀ nc np dw, dw.truncate 8 = peerDev → nc < 2 ^ 63 → r.x22 = np →
          (ptsTo (spF + 0x40#64) .full (leBytes64 (BitVec.ofNat 64 peerName.length)) ∗ ptsTo (spF + 0x48#64) .full (leBytes64 dw) ∗
            ptsTo (spF + 0x58#64) .full (leBytes64 (BitVec.ofNat 64 nc)) ∗ VecHeapOwn m.Block nc np peerName) ⊢
          ParsedCallPost5c8 m.Block spF r (v.toCallVal peerName peerDev)) →
        (∀ (r5 : MachineRegs) (inPtr : BitVec 64) (stdinBuf : SepProp),
          (if decide (origStdin.length ≤ STDIN_CAP) = true then ∃ inCap : Nat, inCap ≤ STDIN_CAP ∧ r5.x23 = BitVec.ofNat 64 inCap ∧
              r5.x27 = BitVec.ofNat 64 origStdin.length ∧ stdinBuf = RustVecU8Buf m.Block inCap inPtr origStdin else r5.x23 = -1#64 ∧ stdinBuf = emp) →
          (if validWithinStdinCap v origStdin = true then ∃ inCap : Nat, inCap ≤ STDIN_CAP ∧ r5.x23 = BitVec.ofNat 64 inCap ∧
              r5.x27 = BitVec.ofNat 64 (validEffInput v origStdin).length ∧ stdinBuf = RustVecU8Buf m.Block inCap inPtr (validEffInput v origStdin) else r5.x23 = -1#64 ∧ stdinBuf = emp)) →
        ∀ (nc : Nat) (np dw : BitVec 64), dw.truncate 8 = peerDev → nc < 2 ^ 63 → rb550.x22 = np → rb550.x25 = x25Val → rb550.x28 = 0#64 →
          Reaches onExit (pl.atomAddr mainAtom.id + 0x568#64)
            (ctx ∗ regsOwn rb68 ∗ StackBelow spF (mainStackRem m rstk) ∗ ptsToUninit spF 64 ∗
              ptsToU64 (spF + 0x40#64) .full (BitVec.ofNat 64 peerName.length) ∗ ptsToU64 (spF + 0x48#64) .full dw ∗
              ptsToUninit (spF + 0x50#64) 8 ∗ ptsToU64 (spF + 0x58#64) .full (BitVec.ofNat 64 nc) ∗ ptsToUninit (spF + 0x60#64) 1056 ∗
              VecHeapOwn m.Block nc np peerName ∗ stdinStream origStdin ∗ fdCredit 1 ∗ fsEntries .full entries ∗ m.Heap pa0 sa0 ∗
              (readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗ rest))
            (fun pc' => ⌜pc' = rb0.x30⌝ ∗ AtomSep.sepExists fun rb' => ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp (mainStackNeed m rstk) ∗ postRes rb') := by
      intro tag x25Val htg hpk htr_in nc np dw htr hnc63 hx22_0 hx25_0 hx28_0
      exact step_568_send_recv deps hsp0_al hsp0_bnd htg hphys hslots hcoins_ent (by rw [hrb68]) (by rw [hrb68])
        (by rw [hrb68]; exact hx22_0) (by rw [hrb68]) (by rw [hrb68]; exact hx25_0) (by rw [hrb68]; exact hx28_0) (by rw [hrb68]) (by rw [hrb68]; exact hsm68)
        fun rb5c8 inPtr pa1 sa1 stdinBuf hpa1 hsa1 hs5 h19_5 h20_5 h22_5 h24_5 h25_5 h29_5 hsm5 hst5 => by
          refine reaches_ent1 (hpk rb5c8 h20_5 h25_5 nc np dw htr hnc63 h22_5) (by sep_frame; exact Entails.rfl) ?_
          exact reaches_perm (hchain rb5c8 inPtr pa1 sa1 stdinBuf hpa1 hsa1 hs5 h19_5 h24_5 h29_5 hsm5 (htr_in rb5c8 inPtr stdinBuf hst5)) (by sep_perm)
    cases v with
    | init addrStr bundleStr =>
      dsimp only [ValidCliArgv.toCallVal, ParsedCallAt550]
      sym_open_inv as ⟨nameCap, bundleCap, namePtr, bundlePtr, devWord, htr, hnc63, hbc63, _, _, hx21_0, hx22_0, hx25_0, hx26_0, hx28_0⟩
      refine Reaches.mono_pre (by sep_rw [openatCap_intro origStdin]; sep_perm) ?_
      exact reaches_perm (step_568_to_5b0 (rb0 := rb0) (rb := rb68) (spF := spF) (nameCap := nameCap) (sRem := mainStackRem m rstk)
        (rest := ptsToU64 (spF + 0x40#64) .full devWord ∗ ptsToU64 (spF + 0x48#64) .full (BitVec.ofNat 64 bundleCap) ∗
          ptsToU64 (spF + 0x58#64) .full namePtr ∗ VecHeapOwn m.Block nameCap namePtr peerName ∗ VecHeapOwn m.Block bundleCap bundlePtr (bytesOfString bundleStr) ∗
          openatCap ∗ fsEntries .full entries ∗ m.Heap pa0 sa0 ∗
          readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗ rest)
        hcode hspF_al hnc63 (by rw [hrb68]) (by rw [hrb68]; exact hx25_0) (by rw [hrb68]; exact hsm68)
        fun rb5b0 hsB h19B h20B h21B h22B h23B h24B h25B h26B h27B h28B h29B hsmB =>
          reaches_perm (step_5b0_init (rb := rb5b0) (spF := spF) (cstrBufPtr := cstrBufPtr) (namePtr := namePtr) (bundlePtr := bundlePtr) (devWord := devWord)
            (nameCap := nameCap) (bundleCap := bundleCap) (pairsLen := pairs.length) (pa0 := pa0) (sa0 := sa0)
            (peerName := peerName) (bundleBs := bytesOfString bundleStr) (peerDev := peerDev)
            deps hspF_al hspF_ge hspF_bnd hphys hslots hcoins_ent htr hnc63 hbc63 hsB (h19B.trans (by rw [hrb68])) h20B
            (h21B.trans ((congrArg MachineRegs.x21 hrb68).trans (by dsimp only [BitVec.zeroExtend, BitVec.truncate]; simp [hx21_0])))
            (h22B.trans ((congrArg MachineRegs.x22 hrb68).trans hx22_0)) h23B (h24B.trans (congrArg MachineRegs.x24 hrb68)) (h25B.trans ((congrArg MachineRegs.x25 hrb68).trans hx25_0))
            (h26B.trans ((congrArg MachineRegs.x26 hrb68).trans hx26_0)) h27B (h28B.trans ((congrArg MachineRegs.x28 hrb68).trans hx28_0)) (h29B.trans (congrArg MachineRegs.x29 hrb68)) hsmB
            (rest := readSavedFrame rb0 ∗ MainCstrBufOwn m.Block cstrBufPtr pairs ∗ CoinsGlobalsOwn pl 1#64 0 ∗ rest)
            fun rb5c8 hs5 h19_5 h23_5 h24_5 h27_5 h29_5 hsm5 => reaches_perm (hchain rb5c8 1#64 pa0 sa0 (RustVecU8Buf m.Block 0 1#64 [])
              (Nat.sub_le _ _) (Nat.sub_le _ _) hs5 h19_5 h24_5 h29_5 hsm5 ⟨0, Nat.zero_le _, h23_5, h27_5, rfl⟩)
              (by dsimp only [ValidCliArgv.toCallVal]; sep_perm)) (by sep_perm)) (by sep_perm)
    | send addrStr =>
      dsimp only [ValidCliArgv.toCallVal, ParsedCallAt550]; sym_open_inv as ⟨nc, np, dw, htr, hnc63, hx22_0, hx25_0, hx28_0⟩
      exact reaches_perm (hsr_common 2#64 0x8000000000000002#64 (.inl ⟨rfl, rfl⟩) (fun r h20 h25 c p w ht hn h22 => by
        unfold ValidCliArgv.toCallVal ParsedCallPost5c8; refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ p)
        refine Entails.trans ?_ (sepExists_intro _ w); exact pure_sepConj_intro_left ⟨ht, hn, h20, h22, h25⟩ Entails.rfl) (fun _ _ _ h => h) nc np dw htr hnc63 hx22_0 hx25_0 hx28_0) (by sep_perm)
    | recv addrStr =>
      dsimp only [ValidCliArgv.toCallVal, ParsedCallAt550]; sym_open_inv as ⟨nc, np, dw, htr, hnc63, hx22_0, hx25_0, hx28_0⟩
      exact reaches_perm (hsr_common 3#64 0x8000000000000003#64 (.inr ⟨rfl, rfl⟩) (fun r h20 h25 c p w ht hn h22 => by
        unfold ValidCliArgv.toCallVal ParsedCallPost5c8; refine Entails.trans ?_ (sepExists_intro _ c); refine Entails.trans ?_ (sepExists_intro _ p)
        refine Entails.trans ?_ (sepExists_intro _ w); exact pure_sepConj_intro_left ⟨ht, hn, h20, h22, h25⟩ Entails.rfl) (fun _ _ _ h => h) nc np dw htr hnc63 hx22_0 hx25_0 hx28_0) (by sep_perm)

end LibsignalBinary.Proofs.Cli.MainExecMain3
