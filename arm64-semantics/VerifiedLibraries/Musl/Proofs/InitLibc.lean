/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
public import VerifiedLibraries.Musl.Proofs.StaticInitTls
public import VerifiedLibraries.Musl.Proofs.Memset
public import VerifiedLibraries.Musl.Proofs.InitDummy
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import ProofLib.Sep.Tactics
import VerifiedLibraries.Musl.Generated.InitLibcV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `__init_libc` Proof (`VerifiedLibraries.Musl.Proofs.InitLibc`)

Verifies `init_libcAtom` (`__init_libc(char **envp, char *pn)`, 432 bytes / 108 instructions) as a
single whole-atom `NoTpidr` function (`Generated.InitLibcV4`) on **ProofLib V4 Shallow**
(`Origins` `MemState`, `ShallowState`, `WorldState`, `RegionLiftTerm`, `regionLiftTerm_loop`,
`regionLiftTerm_seq`, `wpOps_{load,store}_world_erased`, `wpOps_call_shallow_erased`,
`wp_erased_call`, `abiCallOk_of_regionLiftTerm_noTpidrWith_args`):
1. `Origins` holds the 6 mutable musl globals (`__environ`, `__libc`, `__hwcap`, `__sysinfo`,
   `__progname_full`, `__progname`), 2 immutable `.discarded` `execve` slices (`execveTableWords`
   at `sp0` and `argv[0]` C-string at `execveArgvStrBase inputs`), plus the stack-allocated
   `aux[38]` table (`ab 0 + 48`, 304 bytes) allocated into `w.mem` upon `bl memset`.
2. `ShallowState InitLibcUser` carries the phase resources across `bl memset` (`UninitBuf`
   re-homed into `Origins`), `bl __init_tls` (`tpidrOwn .full oldTp`, `main_tls`, `builtin_tls`,
   `__default_stacksize` → `ErrnoOwn` + `stackSzOut`), and `bl __init_ssp` (`CallSummary`).
3. Three `regionLiftTerm_loop` regions discharge the `envp` scan, `auxv` population
   (`Pure.scanAuxvPairs`), and `argv[0]` basename `'/'` scan; the non-SUID exit reclaims `aux[38]`
   into `allocaRes initLibc_l1.allocas ab` and returns.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Process AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Proofs
open VerifiedLibraries.Musl.Generated.InitLibcV4

/-! ## 1. Context, Placement, & Contract (`initLibcCtx`, `MuslInitLibcPlacement`, `initLibcSpec`) -/

public section

/-- Persistent code-atom and GOT context required by `init_libcAtom` and its callees
    (`memset`, `__init_tls` → `__copy_tls` + `__init_tp` → `__set_thread_area`, `__init_ssp`). -/
@[expose] def initLibcCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded init_libcAtom pl ∗ CodeAtomLoaded memsetAtom pl ∗
  CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
  CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
  CodeAtomLoaded init_sspAtom pl ∗ GotSlotFrozen pl (.sym "_DYNAMIC" true)

instance instSepPersistentInitLibcCtx (pl : LinkPlacement) :
    SepPersistent (initLibcCtx pl) := by unfold initLibcCtx; infer_instance

/-- Pure symbol-resolution, veneer-absence, and `.bss` address-bound side conditions for
    `__init_libc` and its callees on `pl : LinkPlacement`. Every field defaults to `by decide` so
    concrete linked ELF placements instantiate `{}` automatically. -/
structure MuslInitLibcPlacement (pl : LinkPlacement) : Prop where
  init_libc_sym : pl.symAddr "__init_libc" = pl.atomAddr init_libcAtom.id := by decide
  memset_sym : pl.symAddr "memset" = pl.atomAddr memsetAtom.id := by decide
  ven_memset : pl.veneerAt init_libcAtom.id 0x28 = none := by decide
  init_tls_sym : pl.symAddr "__init_tls" = pl.atomAddr init_tlsAtom.id := by decide
  ven_init_tls : pl.veneerAt init_libcAtom.id 0xe0 = none := by decide
  copy_tls_sym : pl.symAddr "__copy_tls" = pl.atomAddr copy_tlsAtom.id := by decide
  ven_copy_tls : pl.veneerAt init_tlsAtom.id 0x17c = none := by decide
  init_tp_sym : pl.symAddr "__init_tp" = pl.atomAddr init_tpAtom.id := by decide
  ven_init_tp : pl.veneerAt init_tlsAtom.id 0x180 = none := by decide
  set_tp_sym : pl.symAddr "__set_thread_area" = pl.atomAddr set_thread_areaAtom.id := by decide
  ven_set_tp : pl.veneerAt init_tpAtom.id 0x14 = none := by decide
  init_ssp_sym : pl.symAddr "__init_ssp" = pl.atomAddr init_sspAtom.id := by decide
  ndef_init_ssp : pl.undefWeak "__init_ssp" = false := by decide
  ven_init_ssp : pl.veneerAt init_libcAtom.id 0xe8 = none := by decide
  environ_sym : pl.symAddr "__environ" = pl.atomAddr environAtom.id := by decide
  libc_sym : pl.symAddr "__libc" = pl.atomAddr libcAtom.id := by decide
  hwcap_sym : pl.symAddr "__hwcap" = pl.atomAddr hwcapAtom.id := by decide
  sysinfo_sym : pl.symAddr "__sysinfo" = pl.atomAddr sysinfoAtom.id := by decide
  progname_full_sym : pl.symAddr "__progname_full" = pl.atomAddr progname_fullAtom.id := by decide
  progname_sym : pl.symAddr "__progname" = pl.atomAddr prognameAtom.id := by decide
  default_stacksize_sym :
    pl.symAddr "__default_stacksize" = pl.atomAddr default_stacksizeAtom.id := by decide
  libc_bound : (pl.atomAddr libcAtom.id).toNat + libcAtom.size ≤ 2 ^ 64 := by decide
  builtin_tls_bound :
    (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 := by decide

/-- Initial writable `.data` and zero-initialized `.bss` globals consumed by `__init_libc`. -/
@[expose] def initLibcGlobalsInit (pl : LinkPlacement) : SepProp :=
  RWDataAtomInit default_stacksizeAtom pl ∗ BssDataAtomInit environAtom pl ∗
  BssDataAtomInit hwcapAtom pl ∗ BssDataAtomInit sysinfoAtom pl ∗
  BssDataAtomInit progname_fullAtom pl ∗ BssDataAtomInit prognameAtom pl ∗
  BssDataAtomInit libcAtom pl ∗ BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl

/-- Initialized global-variable ownership produced by `__init_libc` (retaining full ownership of
    all non-TLS globals so callers can inspect, frame, or discard them). -/
@[expose] def initLibcGlobalsPost (pl : LinkPlacement) : SepProp :=
  (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
    ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
  (∃ₛ environOut, ⌜environOut.length = environAtom.size⌝ ∗
    ptsTo (pl.symAddr "__environ") .full environOut) ∗
  (∃ₛ hwcapOut, ⌜hwcapOut.length = hwcapAtom.size⌝ ∗
    ptsTo (pl.symAddr "__hwcap") .full hwcapOut) ∗
  (∃ₛ sysinfoOut, ⌜sysinfoOut.length = sysinfoAtom.size⌝ ∗
    ptsTo (pl.symAddr "__sysinfo") .full sysinfoOut) ∗
  (∃ₛ progFullOut, ⌜progFullOut.length = progname_fullAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname_full") .full progFullOut) ∗
  (∃ₛ progOut, ⌜progOut.length = prognameAtom.size⌝ ∗
    ptsTo (pl.symAddr "__progname") .full progOut) ∗
  (∃ₛ libcOut, ⌜libcOut.length = libcAtom.size⌝ ∗
    ptsTo (pl.symAddr "__libc") .full libcOut)

/-- AAPCS64 contract for `__init_libc(envp, pn)` (`stackNeed = 480 = 400 + 80`) on a static binary
    with no `PT_TLS` program header (`∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32`). -/
@[expose] def initLibcSpec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) : AbiSpec where
  stackNeed := 480
  pre := fun rb =>
    ⌜rb.x0 = execveEnvpPtr sp0 inputs ∧ rb.x1 = execveArgvStrBase inputs ∧ phnum < 2 ^ 64 ∧
      phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
      (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
    ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsInit pl ∗ tpidrOwn .full oldTp
  post := fun _ _ =>
    ErrnoOwn ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsPost pl

#derive_abi_frames initLibcSpec

end

/-! ## 2. Pure Byte-Slice, Execve-Table, Auxiliary-Table, & BitVec Helpers -/

private theorem bv64_page_add_lo12 (a : BitVec 64) :
    (a &&& 0xfffffffffffff000#64) + (a &&& 0xfff#64) = a := by
  have hdisj : (a &&& 0xfffffffffffff000#64) &&& (a &&& 0xfff#64) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h0 : ((0xfffffffffffff000#64 : BitVec 64).getLsbD i &&
        (0xfff#64 : BitVec 64).getLsbD i) = false := by revert i hi; decide
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    cases a.getLsbD i with
    | false => rfl
    | true => simpa using h0
  have hor : (a &&& 0xfffffffffffff000#64) ||| (a &&& 0xfff#64) = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have h1 : ((0xfffffffffffff000#64 : BitVec 64).getLsbD i ||
        (0xfff#64 : BitVec 64).getLsbD i) = true := by revert i hi; decide
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
    cases a.getLsbD i with
    | false => rfl
    | true => simpa using h1
  rw [BitVec.add_eq_or_of_and_eq_zero (x := a &&& 0xfffffffffffff000#64) (y := a &&& 0xfff#64) hdisj]
  exact hor

private theorem bv64_add_sub_cancel_left (a b : BitVec 64) : (a + b) - a = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

private theorem bv64_add_one_add_neg_one (x : BitVec 64) :
    (x + 1#64) + 0xffffffffffffffff#64 = x := by
  rw [BitVec.add_assoc, show (1#64 : BitVec 64) + 0xffffffffffffffff#64 = 0#64 by decide,
    BitVec.add_zero]

private theorem bv_shiftLeft3_eq_ofNat_mul8 {tag : BitVec 64} (htag : tag.toNat < Pure.auxCnt) :
    tag <<< 3 = BitVec.ofNat 64 (8 * tag.toNat) := by
  have hlt : tag.toNat < 38 := htag
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  rw [show tag.toNat <<< 3 = 8 * tag.toNat by omega, Nat.mod_eq_of_lt (by omega)]

private theorem replicate_zero_flatMap_leBytes64 (n : Nat) :
    (List.replicate n 0#64).flatMap leBytes64 = List.replicate (8 * n) 0#8 := by
  have hz : leBytes64 0#64 = [0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8, 0#8] := by decide
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.flatMap_cons, hz, ih]; rfl

private theorem initAuxTable_flatMap_leBytes64 :
    Pure.initAuxTable.flatMap leBytes64 = List.replicate 304 0#8 :=
  replicate_zero_flatMap_leBytes64 Pure.auxCnt

private theorem flatMap_leBytes64_length (tbl : List (BitVec 64)) :
    (tbl.flatMap leBytes64).length = 8 * tbl.length := by
  induction tbl with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.length_append, AtomSep.Pure.leBytes64_length, ih,
      List.length_cons]; omega

private theorem drop_eight_add_leBytes64 (w : BitVec 64) (n : Nat) (rest : List (BitVec 8)) :
    List.drop (8 * (n + 1)) (leBytes64 w ++ rest) = List.drop (8 * n) rest := by
  have hw : (leBytes64 w).length = 8 := AtomSep.Pure.leBytes64_length w
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hw]; omega), List.nil_append,
    show 8 * (n + 1) - (leBytes64 w).length = 8 * n by rw [hw]; omega]

private theorem readSlice_flatMap_leBytes64 :
    ∀ (tbl : List (BitVec 64)) (k : Nat) (hk : k < tbl.length),
      AtomSep.Pure.readSlice (tbl.flatMap leBytes64) (8 * k) 8 = leBytes64 (tbl[k]'hk)
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: ws, 0, _ => by
    unfold AtomSep.Pure.readSlice
    simp only [Nat.mul_zero, List.drop_zero, List.flatMap_cons, List.getElem_cons_zero]
    exact List.take_left' (AtomSep.Pure.leBytes64_length w)
  | w :: ws, k + 1, hk => by
    unfold AtomSep.Pure.readSlice; rw [List.flatMap_cons, drop_eight_add_leBytes64]
    exact readSlice_flatMap_leBytes64 ws k (Nat.lt_of_succ_lt_succ hk)

private theorem writeSlice_flatMap_leBytes64 :
    ∀ (tbl : List (BitVec 64)) (k : Nat) (val : BitVec 64), k < tbl.length →
      AtomSep.Pure.writeSlice (tbl.flatMap leBytes64) (8 * k) (leBytes64 val) =
        (tbl.set k val).flatMap leBytes64
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | w :: ws, 0, val, _ => by
    simp only [Nat.mul_zero, List.flatMap_cons, List.set_cons_zero]
    exact AtomSep.writeSlice_append_left_exact (by simp [AtomSep.Pure.leBytes64_length])
  | w :: ws, k + 1, val, hk => by
    simp only [List.flatMap_cons, List.set_cons_succ]
    rw [AtomSep.writeSlice_append_right_of_le (AtomSep.Pure.leBytes64_length w) (by omega),
      show 8 * (k + 1) - 8 = 8 * k by omega,
      writeSlice_flatMap_leBytes64 ws k val (Nat.lt_of_succ_lt_succ hk)]

private theorem spliceBytes_eq_writeSlice_of_len {bs newBs : Bytes} {off len : Nat}
    (hlen : newBs.length = len) :
    spliceBytes bs off len newBs = AtomSep.Pure.writeSlice bs off newBs := by
  subst hlen; simp [spliceBytes, AtomSep.Pure.writeSlice, List.append_assoc]

private theorem word64OfBytesLE_flatMap_leBytes64 (tbl : List (BitVec 64)) (k : Nat)
    (hk : k < tbl.length) : word64OfBytesLE (tbl.flatMap leBytes64) (8 * k) = tbl[k]'hk := by
  have hbnd : 8 * k + 8 ≤ (tbl.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length]; omega
  have hle : leBytes64 (word64OfBytesLE (tbl.flatMap leBytes64) (8 * k)) =
      leBytes64 (tbl[k]'hk) := by
    rw [AtomSep.Pure.leBytes64_word64OfBytesLE hbnd]; exact readSlice_flatMap_leBytes64 tbl k hk
  simpa using congrArg (fun bs => word64OfBytesLE bs 0) hle

private theorem flatMap_bytesLE8_eq_leBytes64 (ws : List (BitVec 64)) :
    ws.flatMap (Obj.bytesLE 8) = ws.flatMap leBytes64 :=
  congrArg (fun f => ws.flatMap f) (funext fun w => (AtomSep.Pure.leBytes64_eq_bytesLE w).symm)

private theorem pure_scanAuxvPairs_eq_foldl (pairs : List (BitVec 64 × BitVec 64))
    (tbl : List (BitVec 64)) (tag : BitVec 64)
    (htbl : tbl.length = Pure.auxCnt) (htag : tag.toNat < Pure.auxCnt) :
    (Pure.scanAuxvPairs pairs tbl)[tag.toNat]'(by simp [htbl, htag]) =
      pairs.foldl (fun acc p => if p.1 == tag then p.2 else acc) (tbl[tag.toNat]'(by omega)) := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p ps ih =>
    simp only [Pure.scanAuxvPairs_cons, List.foldl_cons]
    rw [ih (Pure.updateAuxSlot tbl p.1 p.2) (by simp [htbl])]; congr 1
    by_cases heq : p.1 == tag
    · have hp : p.1 = tag := beq_iff_eq.mp heq; subst hp
      simp only [beq_self_eq_true, ↓reduceIte]
      exact Pure.updateAuxSlot_getElem_same htbl htag
    · simp only [Bool.not_eq_true] at heq
      have hne_nat : tag.toNat ≠ p.1.toNat :=
        fun h => (beq_eq_false_iff_ne.mp heq) (BitVec.eq_of_toNat_eq h.symm)
      simp only [heq, Bool.false_eq_true, ↓reduceIte]
      exact Pure.updateAuxSlot_getElem_ne htbl htag hne_nat

private theorem pure_scanAuxvPairs_init_eq_process (pairs : List (BitVec 64 × BitVec 64))
    (tag : BitVec 64) (htag : tag.toNat < Pure.auxCnt) :
    (Pure.scanAuxvPairs pairs Pure.initAuxTable)[tag.toNat]'(by simp [htag]) =
      AtomSep.Process.scanAuxvPairs pairs tag := by
  rw [pure_scanAuxvPairs_eq_foldl pairs Pure.initAuxTable tag Pure.initAuxTable_length htag]
  have hz : Pure.initAuxTable[tag.toNat]'(by simp [htag]) = 0#64 := by simp [Pure.initAuxTable]
  rw [hz]; rfl

private theorem aux_table_slots_of_valid {inputs : ProcessInputs}
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) (hv : inputs.Valid) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let tbl := Pure.scanAuxvPairs pairs Pure.initAuxTable
    tbl.length = Pure.auxCnt ∧ tbl[3]'(by simp [tbl]; decide) = phdrAddr ∧
    tbl[4]'(by simp [tbl]; decide) = 56#64 ∧ tbl[5]'(by simp [tbl]; decide) = BitVec.ofNat 64 phnum ∧
    tbl[6]'(by simp [tbl]; decide) = 4096#64 ∧
    tbl[11]'(by simp [tbl]; decide) = tbl[12]'(by simp [tbl]; decide) ∧
    tbl[13]'(by simp [tbl]; decide) = tbl[14]'(by simp [tbl]; decide) ∧
    tbl[23]'(by simp [tbl]; decide) = 0#64 := by
  intro pairs tbl
  have hscan := AtomSep.Process.scanAuxvPairs_execveAuxvEntries phdrAddr 56 phnum entryAddr hv.2.1.1
  dsimp only at hscan
  rcases hscan with ⟨_, h3, h4, h5, h6, _, _, _, h11, h12, h13, h14, _, _, _, h23, _, _, _, _,
    huid_eq, hgid_eq, _⟩
  have heq : ∀ (tag : BitVec 64) (htag : tag.toNat < Pure.auxCnt),
      tbl[tag.toNat]'(by simp [tbl, htag]) = AtomSep.Process.scanAuxvPairs pairs tag :=
    fun tag htag => pure_scanAuxvPairs_init_eq_process pairs tag htag
  refine ⟨by simp [tbl], (heq 3#64 (by decide)).trans h3, (heq 4#64 (by decide)).trans h4,
    (heq 5#64 (by decide)).trans h5, (heq 6#64 (by decide)).trans h6,
    ((heq 11#64 (by decide)).trans (h11.trans huid_eq)).trans ((heq 12#64 (by decide)).trans h12).symm,
    ((heq 13#64 (by decide)).trans (h13.trans hgid_eq)).trans ((heq 14#64 (by decide)).trans h14).symm,
    (heq 23#64 (by decide)).trans h23⟩

private theorem val_encodeLE_w64 (w : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 w) = leBytes64 w := by
  change (List.range 8).map (fun i => (w >>> (8 * i)).truncate 8) = leBytes64 w
  simp only [leBytes64, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, Nat.mul_zero, BitVec.ushiftRight_zero]
  rfl

private theorem val_decodeLE_w64_leBytes64 (w : BitVec 64) :
    Val.decodeLE .w64 (leBytes64 w) = .int .w64 w := by
  rw [← val_encodeLE_w64]; exact Val.decodeLE_encodeLE .w64 rfl

private theorem val_decodeLE_w8_singleton (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  have h : [b] = Val.encodeLE .w8 (.int .w8 b) := by
    change [b] = (List.range 1).map (fun i => (b >>> (8 * i)).truncate 8)
    simp [BitVec.truncate]
  rw [h]; exact Val.decodeLE_encodeLE .w8 rfl

private theorem trunc32_zext64_zext8_ne_zero {b : BitVec 8} (hb : b ≠ 0#8) :
    ((b.zeroExtend 64).truncate 32 != 0#32) = true := by
  apply bne_iff_ne.mpr; intro hz; apply hb; apply BitVec.eq_of_toNat_eq
  have hnat := congrArg BitVec.toNat hz
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at hnat ⊢
  have hlt : b.toNat < 256 := b.isLt; omega

private theorem getElem_flatMap_pair_even :
    ∀ (ps : List (BitVec 64 × BitVec 64)) (k : Nat) (hk : k < ps.length),
      (ps.flatMap fun (t, v) => [t, v])[2 * k]'(by rw [ElfInitCore.length_flatMap_pair_words]; omega) =
        (ps[k]'hk).1
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ps, k + 1, hk => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, List.getElem_cons_succ]
    exact getElem_flatMap_pair_even ps k (Nat.lt_of_succ_lt_succ hk)

private theorem getElem_flatMap_pair_odd :
    ∀ (ps : List (BitVec 64 × BitVec 64)) (k : Nat) (hk : k < ps.length),
      (ps.flatMap fun (t, v) => [t, v])[2 * k + 1]'(by rw [ElfInitCore.length_flatMap_pair_words]; omega) =
        (ps[k]'hk).2
  | [], _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | _ :: ps, k + 1, hk => by
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      show 2 * (k + 1) + 1 = (2 * k + 1 + 1) + 1 by omega, List.getElem_cons_succ]
    exact getElem_flatMap_pair_odd ps k (Nat.lt_of_succ_lt_succ hk)

private theorem getElem_append_mid {α : Type _} {pre mid suf : List α} {idx k : Nat}
    (hidx : idx = pre.length + k) (hk : k < mid.length) :
    ∃ (h : idx < (pre ++ mid ++ suf).length), (pre ++ mid ++ suf)[idx]'h = mid[k]'hk := by
  have h : idx < (pre ++ mid ++ suf).length := by simp only [List.length_append]; omega
  refine ⟨h, ?_⟩
  subst hidx
  rw [List.getElem_append_left (by simp only [List.length_append]; omega),
      List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

private theorem execveTableWords_unpadded (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    ∃ pad : List (BitVec 64),
      execveTableWords inputs phdrAddr 56 phnum entryAddr =
        ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
        (execveEnvpAddrs inputs ++ [0#64]) ++
        ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++ [(AuxvTag.null, 0#64)]).flatMap
          fun (t, v) => [t, v]) ++ pad := by
  dsimp only [execveTableWords, ElfInitCore.execveTableWordsFor]
  exact ⟨[], by
    simp only [execveArgvAddrs, execveEnvpAddrs, execveAuxvEntries, execveFixedAuxvEntries,
      ElfInitCore.execveAuxvEntriesFor, ElfInitCore.execveFixedAuxvEntriesFor,
      List.append_assoc, List.append_nil]⟩

private theorem execveTableWords_envp_getElem (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    {j : Nat} (hj : j < inputs.envp.length) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    ∃ (hidx : inputs.argv.length + 2 + j < ws.length),
      ws[inputs.argv.length + 2 + j]'hidx = (execveEnvpAddrs inputs)[j]'(by simp [hj]) := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  have h1 : ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]).length =
      inputs.argv.length + 2 := by simp
  have hmid := getElem_append_mid
    (pre := [BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64])
    (mid := execveEnvpAddrs inputs)
    (suf := [0#64] ++ ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
      [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad)
    (idx := inputs.argv.length + 2 + j) (k := j) (by omega) (by simp [hj])
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr =
      ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
      execveEnvpAddrs inputs ++
      ([0#64] ++ ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
        [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad) := by
    rw [hws]; simp [List.append_assoc]
  simpa [hws'] using hmid

private theorem execveTableWords_envp_null (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    ∃ (hidx : inputs.argv.length + 2 + inputs.envp.length < ws.length),
      ws[inputs.argv.length + 2 + inputs.envp.length]'hidx = 0#64 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  have h1 : ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64] ++
      execveEnvpAddrs inputs).length = inputs.argv.length + 2 + inputs.envp.length := by simp; omega
  have hmid := getElem_append_mid
    (pre := [BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64] ++
      execveEnvpAddrs inputs)
    (mid := [0#64])
    (suf := ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
      [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad)
    (idx := inputs.argv.length + 2 + inputs.envp.length) (k := 0) (by omega) (by simp)
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr =
      ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64] ++
        execveEnvpAddrs inputs) ++ [0#64] ++
      (((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
        [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]) ++ pad) := by
    rw [hws]; simp [List.append_assoc]
  simpa [hws'] using hmid

private theorem execveTableWords_auxv_tag (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    {k : Nat} (hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    let idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k
    ∃ (hidx : idx < ws.length),
      ws[idx]'hidx = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).1 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  let pre := ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
    (execveEnvpAddrs inputs ++ [0#64])
  let aux := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
    [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]
  have hpre : pre.length = inputs.argv.length + inputs.envp.length + 3 := by simp [pre]; omega
  have haux : 2 * k < aux.length := by
    have hl : aux.length = 2 * ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length + 1) := by
      dsimp only [aux]
      rw [ElfInitCore.length_flatMap_pair_words, List.length_append, List.length_singleton]
    omega
  obtain ⟨h, heq⟩ := getElem_append_mid (pre := pre) (mid := aux) (suf := pad)
    (idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k) (k := 2 * k) (by omega) haux
  have hget : aux[2 * k]'haux = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).1 := by
    dsimp only [aux]
    rw [getElem_flatMap_pair_even _ k (by rw [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left hk]
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr = pre ++ aux ++ pad := hws
  refine ⟨by rw [hws']; exact h, ?_⟩
  simpa only [hws'] using heq.trans hget

private theorem execveTableWords_auxv_val (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    {k : Nat} (hk : k < (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length) :
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    let idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k + 1
    ∃ (hidx : idx < ws.length),
      ws[idx]'hidx = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).2 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  let pre := ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
    (execveEnvpAddrs inputs ++ [0#64])
  let aux := (execveAuxvEntries inputs phdrAddr 56 phnum entryAddr ++
    [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]
  have hpre : pre.length = inputs.argv.length + inputs.envp.length + 3 := by simp [pre]; omega
  have haux : 2 * k + 1 < aux.length := by
    have hl : aux.length = 2 * ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr).length + 1) := by
      dsimp only [aux]
      rw [ElfInitCore.length_flatMap_pair_words, List.length_append, List.length_singleton]
    omega
  obtain ⟨h, heq⟩ := getElem_append_mid (pre := pre) (mid := aux) (suf := pad)
    (idx := inputs.argv.length + inputs.envp.length + 3 + 2 * k + 1) (k := 2 * k + 1) (by omega) haux
  have hget : aux[2 * k + 1]'haux = ((execveAuxvEntries inputs phdrAddr 56 phnum entryAddr)[k]'hk).2 := by
    dsimp only [aux]
    rw [getElem_flatMap_pair_odd _ k (by rw [List.length_append, List.length_singleton]; omega),
      List.getElem_append_left hk]
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr = pre ++ aux ++ pad := hws
  refine ⟨by rw [hws']; exact h, ?_⟩
  simpa only [hws'] using heq.trans hget

private theorem execveTableWords_auxv_null (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64) :
    let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
    let ws := execveTableWords inputs phdrAddr 56 phnum entryAddr
    let idx := inputs.argv.length + inputs.envp.length + 3 + 2 * pairs.length
    ∃ (hidx : idx < ws.length), ws[idx]'hidx = 0#64 := by
  obtain ⟨pad, hws⟩ := execveTableWords_unpadded inputs phdrAddr phnum entryAddr
  let pairs := execveAuxvEntries inputs phdrAddr 56 phnum entryAddr
  let pre := ([BitVec.ofNat 64 inputs.argv.length] ++ execveArgvAddrs inputs ++ [0#64]) ++
    (execveEnvpAddrs inputs ++ [0#64])
  let aux := (pairs ++ [(AuxvTag.null, 0#64)]).flatMap fun (t, v) => [t, v]
  have hpre : pre.length = inputs.argv.length + inputs.envp.length + 3 := by simp [pre]; omega
  have haux : 2 * pairs.length < aux.length := by
    have hl : aux.length = 2 * (pairs.length + 1) := by
      dsimp only [aux]
      rw [ElfInitCore.length_flatMap_pair_words, List.length_append, List.length_singleton]
    omega
  obtain ⟨h, heq⟩ := getElem_append_mid (pre := pre) (mid := aux) (suf := pad)
    (idx := inputs.argv.length + inputs.envp.length + 3 + 2 * pairs.length)
    (k := 2 * pairs.length) (by omega) haux
  have hget : aux[2 * pairs.length]'haux = 0#64 := by
    dsimp only [aux]
    rw [getElem_flatMap_pair_even _ pairs.length (by simp), List.getElem_append_right (Nat.le_refl _)]
    simp [AuxvTag.null]
  have hws' : execveTableWords inputs phdrAddr 56 phnum entryAddr = pre ++ aux ++ pad := hws
  refine ⟨by rw [hws']; exact h, ?_⟩
  simpa only [hws'] using heq.trans hget

/-! ## 3. Shallow World State (`InitLibcRun`, `InitLibcUser`, `Origins` Steppers) -/

/-- Static parameters for a single invocation of `__init_libc`. -/
private structure InitLibcRun where
  pl : LinkPlacement
  sp0 : BitVec 64
  inputs : ProcessInputs
  phdrAddr : BitVec 64
  phnum : Nat
  entryAddr : BitVec 64
  phdrBytes : List (BitVec 8)
  oldTp : BitVec 64
  s0 : List (BitVec 8)
  ab0 : BitVec 64
  stackSzBs : List (BitVec 8)

private abbrev InitLibcRun.auxBase (r : InitLibcRun) : BitVec 64 := r.ab0 + 48#64
private abbrev InitLibcRun.argv0Ptr (r : InitLibcRun) : BitVec 64 := execveArgvStrBase r.inputs
private abbrev InitLibcRun.envpPtr (r : InitLibcRun) : BitVec 64 := execveEnvpPtr r.sp0 r.inputs
private abbrev InitLibcRun.auxvPtr (r : InitLibcRun) : BitVec 64 := execveAuxvPtr r.sp0 r.inputs
private abbrev InitLibcRun.tableWords (r : InitLibcRun) : List (BitVec 64) :=
  execveTableWords r.inputs r.phdrAddr 56 r.phnum r.entryAddr
private abbrev InitLibcRun.tableBytes (r : InitLibcRun) : Bytes :=
  r.tableWords.flatMap (Obj.bytesLE 8)
private abbrev InitLibcRun.pairs (r : InitLibcRun) : List (BitVec 64 × BitVec 64) :=
  execveAuxvEntries r.inputs r.phdrAddr 56 r.phnum r.entryAddr
private abbrev InitLibcRun.tblFinal (r : InitLibcRun) : List (BitVec 64) :=
  Pure.scanAuxvPairs r.pairs Pure.initAuxTable

/-- Pure validity and non-wrap bounds for all 9 `Origins` in `InitLibcRun`. -/
private structure InitLibcRunOk (r : InitLibcRun) : Prop where
  hv : r.inputs.Valid
  hsp0 : r.sp0 = execveInitialSp r.inputs
  hphnum_lt : r.phnum < 2 ^ 64
  hphdr_len : r.phdrBytes.length = 56 * r.phnum
  hphdr_bound : r.phdrAddr.toNat + 56 * r.phnum ≤ 2 ^ 64
  hno_tls : ∀ i < r.phnum, word32OfBytesLE r.phdrBytes (56 * i) ≠ 7#32
  hs0_nn : 0#8 ∉ r.s0
  hargv0_nz : r.argv0Ptr ≠ 0#64
  hstack_len : r.stackSzBs.length = default_stacksizeAtom.size
  hbuiltin_bound : (r.pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64
  nw_environ : (r.pl.symAddr "__environ").toNat + environAtom.size ≤ 2 ^ 64
  nw_libc : (r.pl.symAddr "__libc").toNat + libcAtom.size ≤ 2 ^ 64
  nw_hwcap : (r.pl.symAddr "__hwcap").toNat + hwcapAtom.size ≤ 2 ^ 64
  nw_sysinfo : (r.pl.symAddr "__sysinfo").toNat + sysinfoAtom.size ≤ 2 ^ 64
  nw_progFull : (r.pl.symAddr "__progname_full").toNat + progname_fullAtom.size ≤ 2 ^ 64
  nw_prog : (r.pl.symAddr "__progname").toNat + prognameAtom.size ≤ 2 ^ 64
  nw_table : r.sp0.toNat + r.tableBytes.length ≤ 2 ^ 64
  nw_argv0 : r.argv0Ptr.toNat + (r.s0 ++ [0#8]).length ≤ 2 ^ 64
  nw_ab0 : r.ab0.toNat + 352 ≤ 2 ^ 64

private theorem InitLibcRunOk.nw_aux {r : InitLibcRun} (hok : InitLibcRunOk r) :
    r.auxBase.toNat + 304 ≤ 2 ^ 64 := by
  have h48 : (48#64 : BitVec 64).toNat = 48 := rfl
  have hlt : r.ab0.toNat + 48 < 2 ^ 64 := by have := hok.nw_ab0; omega
  have hadd : r.auxBase.toNat = r.ab0.toNat + 48 := by
    dsimp only [InitLibcRun.auxBase]; rw [BitVec.toNat_add, h48, Nat.mod_eq_of_lt hlt]
  have := hok.nw_ab0; omega

/-- Phase user state carried in `WorldState InitLibcUser` alongside `Origins`. -/
private inductive InitLibcUser
  | preMemset
  | postMemset
  | postTls
  deriving DecidableEq

/-- `ShallowState` interpreting `InitLibcUser` across `memset` and `__init_tls`. -/
private def InitLibcRun.userState (r : InitLibcRun) : ShallowState InitLibcUser SepProp where
  interpState
    | .preMemset =>
        ptsToUninit r.auxBase 304 ∗ ptsToUninit r.ab0 48 ∗
        ptsTo (r.pl.symAddr "__default_stacksize") .full r.stackSzBs ∗
        BssDataAtomInit main_tlsAtom r.pl ∗ BssDataAtomInit builtin_tlsAtom r.pl ∗
        tpidrOwn .full r.oldTp ∗ ptsTo r.phdrAddr .discarded r.phdrBytes ∗
        ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr
    | .postMemset =>
        ptsToUninit r.ab0 48 ∗
        ptsTo (r.pl.symAddr "__default_stacksize") .full r.stackSzBs ∗
        BssDataAtomInit main_tlsAtom r.pl ∗ BssDataAtomInit builtin_tlsAtom r.pl ∗
        tpidrOwn .full r.oldTp ∗ ptsTo r.phdrAddr .discarded r.phdrBytes ∗
        ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr
    | .postTls =>
        ptsToUninit r.ab0 48 ∗ ErrnoOwn ∗
        (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
          ptsTo (r.pl.symAddr "__default_stacksize") .full stackSzOut) ∗
        ptsTo r.phdrAddr .discarded r.phdrBytes ∗
        ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr

/-- 8-origin table before `bl memset` (`__environ`, `__libc`, `__hwcap`, `__sysinfo`,
    `__progname_full`, `__progname`, `execveTable`, `argv[0]`). -/
private def InitLibcRun.preMemsetOrigins (r : InitLibcRun) : Origins :=
  [ some ⟨.mut, ⟨r.pl.symAddr "__environ", environAtom.size⟩⟩,
    some ⟨.mut, ⟨r.pl.symAddr "__libc", libcAtom.size⟩⟩,
    some ⟨.mut, ⟨r.pl.symAddr "__hwcap", hwcapAtom.size⟩⟩,
    some ⟨.mut, ⟨r.pl.symAddr "__sysinfo", sysinfoAtom.size⟩⟩,
    some ⟨.mut, ⟨r.pl.symAddr "__progname_full", progname_fullAtom.size⟩⟩,
    some ⟨.mut, ⟨r.pl.symAddr "__progname", prognameAtom.size⟩⟩,
    some ⟨.immut .discarded, ⟨r.sp0, r.tableBytes.length⟩⟩,
    some ⟨.immut .discarded, ⟨r.argv0Ptr, (r.s0 ++ [0#8]).length⟩⟩ ]

/-- 9-origin table after `bl memset` (adds Origin 8 = `aux[38]` at `r.auxBase`, 304 bytes). -/
private def InitLibcRun.postMemsetOrigins (r : InitLibcRun) : Origins :=
  r.preMemsetOrigins ++ [some ⟨.mut, ⟨r.auxBase, 304⟩⟩]

/-- Initial `MemState` at `__init_libc` entry (before `bl memset`). -/
private def InitLibcRun.initMem (r : InitLibcRun) : MemState where
  origins := r.preMemsetOrigins
  bytes := fun
    | 0 => List.replicate environAtom.size 0#8
    | 1 => List.replicate libcAtom.size 0#8
    | 2 => List.replicate hwcapAtom.size 0#8
    | 3 => List.replicate sysinfoAtom.size 0#8
    | 4 => List.replicate progname_fullAtom.size 0#8
    | 5 => List.replicate prognameAtom.size 0#8
    | 6 => r.tableBytes
    | 7 => r.s0 ++ [0#8]
    | _ => []

private theorem InitLibcRun.wellSized_initMem (r : InitLibcRun) : r.initMem.WellSized := by
  intro i o ho
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
    (simp [InitLibcRun.initMem, InitLibcRun.preMemsetOrigins] at ho; try (subst ho; simp [InitLibcRun.initMem]))

private theorem InitLibcRun.interp_initMem (r : InitLibcRun) :
    interp (L := arm64V4Arch.logic) r.initMem =
      (ptsTo (r.pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
       ptsTo (r.pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
       ptsTo (r.pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
       ptsTo (r.pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
       ptsTo (r.pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
       ptsTo (r.pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
       ptsTo r.sp0 .discarded r.tableBytes ∗
       ptsTo r.argv0Ptr .discarded (r.s0 ++ [0#8])) := by
  simp only [interp, interpFrom, InitLibcRun.initMem, InitLibcRun.preMemsetOrigins, Kind.dq,
    arm64_logic_sepConj, arm64_logic_emp, arm64_logic_ptsTo, sepConj_emp]

/-- Post-`memset` `Origins` + `WorldState` invariant tracked across Blocks 0..18. -/
private structure InitLibcMemInv (r : InitLibcRun) (w : WorldState InitLibcUser)
    (tbl : List (BitVec 64)) (u : InitLibcUser) : Prop where
  hOrigins : w.mem.origins = r.postMemsetOrigins
  hWs : w.mem.WellSized
  hUser : w.user = u
  hTable : w.mem.bytes 6 = r.tableBytes
  hArgv0 : w.mem.bytes 7 = r.s0 ++ [0#8]
  hAux : w.mem.bytes 8 = tbl.flatMap leBytes64
  hTblLen : tbl.length = Pure.auxCnt
  hLibc16 : AtomSep.Pure.readSlice (w.mem.bytes 1) 0x10 8 = leBytes64 0#64
  hLibc40 : AtomSep.Pure.readSlice (w.mem.bytes 1) 0x28 8 = leBytes64 0#64

private theorem InitLibcMemInv.after_writeGlob8 {r : InitLibcRun} {w : WorldState InitLibcUser}
    {tbl : List (BitVec 64)} {u : InitLibcUser} (hinv : InitLibcMemInv r w tbl u)
    {oid : OriginId} (hoid : oid = 0 ∨ oid = 2 ∨ oid = 3 ∨ oid = 4 ∨ oid = 5)
    {val : BitVec 64} :
    InitLibcMemInv r (w.withMem (w.mem.writeSlice ⟨oid, 0, 8⟩ (leBytes64 val))) tbl u := by
  have hne1 : (1 == oid) = false := by rcases hoid with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hne6 : (6 == oid) = false := by rcases hoid with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hne7 : (7 == oid) = false := by rcases hoid with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hne8 : (8 == oid) = false := by rcases hoid with rfl | rfl | rfl | rfl | rfl <;> rfl
  have hBnd : ∀ o, w.mem.origins[oid]? = some (some o) → 0 + 8 ≤ o.ext.len := by
    intro o ho; rw [hinv.hOrigins] at ho
    rcases hoid with rfl | rfl | rfl | rfl | rfl <;>
      (simp [InitLibcRun.postMemsetOrigins, InitLibcRun.preMemsetOrigins] at ho; subst ho; dsimp only; decide)
  refine ⟨hinv.hOrigins, wellSized_writeSlice hinv.hWs (AtomSep.Pure.leBytes64_length val) hBnd,
    hinv.hUser, ?_, ?_, ?_, hinv.hTblLen, ?_, ?_⟩
  · dsimp only [WorldState.withMem, MemState.writeSlice, MemState.writeOrigin]
    rw [hne6]; exact hinv.hTable
  · dsimp only [WorldState.withMem, MemState.writeSlice, MemState.writeOrigin]
    rw [hne7]; exact hinv.hArgv0
  · dsimp only [WorldState.withMem, MemState.writeSlice, MemState.writeOrigin]
    rw [hne8]; exact hinv.hAux
  · dsimp only [WorldState.withMem, MemState.writeSlice, MemState.writeOrigin]
    rw [hne1]; exact hinv.hLibc16
  · dsimp only [WorldState.withMem, MemState.writeSlice, MemState.writeOrigin]
    rw [hne1]; exact hinv.hLibc40

private theorem InitLibcMemInv.after_writeLibc {r : InitLibcRun} {w : WorldState InitLibcUser}
    {tbl : List (BitVec 64)} {u : InitLibcUser} (hinv : InitLibcMemInv r w tbl u)
    {off : Nat} (hoff : off = 8 ∨ off = 48) {val : BitVec 64} :
    InitLibcMemInv r (w.withMem (w.mem.writeSlice ⟨1, off, 8⟩ (leBytes64 val))) tbl u := by
  have hlen1 : (w.mem.bytes 1).length = 104 :=
    hinv.hWs 1 ⟨.mut, ⟨r.pl.symAddr "__libc", libcAtom.size⟩⟩ (by rw [hinv.hOrigins]; rfl)
  have hBnd : ∀ o, w.mem.origins[1]? = some (some o) → off + 8 ≤ o.ext.len := by
    intro o ho; rw [hinv.hOrigins] at ho
    simp [InitLibcRun.postMemsetOrigins, InitLibcRun.preMemsetOrigins] at ho
    subst ho; dsimp only; rcases hoff with rfl | rfl <;> decide
  have hSplice : spliceBytes (w.mem.bytes 1) off 8 (leBytes64 val) =
      AtomSep.Pure.writeSlice (w.mem.bytes 1) off (leBytes64 val) :=
    spliceBytes_eq_writeSlice_of_len (AtomSep.Pure.leBytes64_length val)
  refine ⟨hinv.hOrigins, wellSized_writeSlice hinv.hWs (AtomSep.Pure.leBytes64_length val) hBnd,
    hinv.hUser, hinv.hTable, hinv.hArgv0, hinv.hAux, hinv.hTblLen, ?_, ?_⟩
  · change AtomSep.Pure.readSlice (spliceBytes (w.mem.bytes 1) off 8 (leBytes64 val)) 0x10 8 = _
    rw [hSplice, AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlen1]; rcases hoff with rfl | rfl <;> decide)
      (by rw [AtomSep.Pure.leBytes64_length]; rcases hoff with rfl | rfl; exact Or.inr (by decide); exact Or.inl (by decide))]
    exact hinv.hLibc16
  · change AtomSep.Pure.readSlice (spliceBytes (w.mem.bytes 1) off 8 (leBytes64 val)) 0x28 8 = _
    rw [hSplice, AtomSep.Pure.readSlice_writeSlice_disjoint
      (by rw [AtomSep.Pure.leBytes64_length, hlen1]; rcases hoff with rfl | rfl <;> decide)
      (by rw [AtomSep.Pure.leBytes64_length]; rcases hoff with rfl | rfl; exact Or.inr (by decide); exact Or.inl (by decide))]
    exact hinv.hLibc40

private theorem InitLibcMemInv.after_writeAux {r : InitLibcRun} {w : WorldState InitLibcUser}
    {tbl : List (BitVec 64)} {u : InitLibcUser} (hinv : InitLibcMemInv r w tbl u)
    {k : Nat} (hk : k < Pure.auxCnt) {val : BitVec 64} :
    InitLibcMemInv r (w.withMem (w.mem.writeSlice ⟨8, 8 * k, 8⟩ (leBytes64 val)))
      (tbl.set k val) u := by
  have hBnd : ∀ o, w.mem.origins[8]? = some (some o) → 8 * k + 8 ≤ o.ext.len := by
    intro o ho; rw [hinv.hOrigins] at ho
    simp [InitLibcRun.postMemsetOrigins, InitLibcRun.preMemsetOrigins] at ho
    subst ho; dsimp only; have : Pure.auxCnt = 38 := rfl; omega
  have hSplice : spliceBytes (w.mem.bytes 8) (8 * k) 8 (leBytes64 val) =
      (tbl.set k val).flatMap leBytes64 := by
    rw [spliceBytes_eq_writeSlice_of_len (AtomSep.Pure.leBytes64_length val), hinv.hAux]
    exact writeSlice_flatMap_leBytes64 tbl k val (by rw [hinv.hTblLen]; exact hk)
  refine ⟨hinv.hOrigins, wellSized_writeSlice hinv.hWs (AtomSep.Pure.leBytes64_length val) hBnd,
    hinv.hUser, hinv.hTable, hinv.hArgv0, ?_, by simp [hinv.hTblLen], hinv.hLibc16, hinv.hLibc40⟩
  simpa [WorldState.withMem, MemState.writeSlice, MemState.writeOrigin] using hSplice

/-- Step a 64-bit `Op.load` from Origin 8 (`aux[idx]`). -/
private theorem wpOps_load_aux_world {r : InitLibcRun} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState InitLibcUser} {tbl : List (BitVec 64)} {u : InitLibcUser}
    {idx : Nat} {F : SepProp}
    (hok : InitLibcRunOk r) (hinv : InitLibcMemInv r w tbl u) (hidx : idx < Pure.auxCnt)
    (hAddr : (envGet env addrVar).as64 = r.auxBase + BitVec.ofNat 64 (8 * idx))
    (hCont : (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (tbl[idx]'(by rw [hinv.hTblLen]; exact hidx)) :: env) k) :
    (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have ho : w.mem.origins[8]? = some (some ⟨.mut, ⟨r.auxBase, 304⟩⟩) := by
    rw [hinv.hOrigins]; rfl
  have hle : 8 * idx + 8 ≤ 304 := by have : Pure.auxCnt = 38 := rfl; omega
  refine wpOps_load_world_erased (s := ⟨8, 8 * idx, 8⟩) ho
    ⟨rfl, ⟨.mut, ⟨r.auxBase, 304⟩⟩, ho, hok.nw_aux, hle, hAddr⟩ hinv.hWs ?_
  have hRead : w.mem.readSlice ⟨8, 8 * idx, 8⟩ =
      leBytes64 (tbl[idx]'(by rw [hinv.hTblLen]; exact hidx)) := by
    unfold MemState.readSlice
    rw [hinv.hAux]
    exact readSlice_flatMap_leBytes64 tbl idx (by rw [hinv.hTblLen]; exact hidx)
  rw [hRead, val_decodeLE_w64_leBytes64]
  exact hCont

/-- Step a 64-bit `Op.store` into Origin 8 (`aux[idx]`). -/
private theorem wpOps_store_aux_world {r : InitLibcRun} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState InitLibcUser} {tbl : List (BitVec 64)} {u : InitLibcUser}
    {idx : Nat} {val : BitVec 64} {F : SepProp}
    (hok : InitLibcRunOk r) (hinv : InitLibcMemInv r w tbl u) (hidx : idx < Pure.auxCnt)
    (hAddr : (envGet env addrVar).as64 = r.auxBase + BitVec.ofNat 64 (8 * idx))
    (hVal : envGet env valVar = .int .w64 val)
    (hCont : (interpWorld r.userState
        (w.withMem (w.mem.writeSlice ⟨8, 8 * idx, 8⟩ (leBytes64 val))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  have ho : w.mem.origins[8]? = some (some ⟨.mut, ⟨r.auxBase, 304⟩⟩) := by
    rw [hinv.hOrigins]; rfl
  have hle : 8 * idx + 8 ≤ 304 := by have : Pure.auxCnt = 38 := rfl; omega
  refine wpOps_store_world_erased (s := ⟨8, 8 * idx, 8⟩)
    ⟨⟨.mut, ⟨r.auxBase, 304⟩⟩, ho, rfl, hok.nw_aux, hle⟩
    ⟨rfl, ⟨.mut, ⟨r.auxBase, 304⟩⟩, ho, hok.nw_aux, hle, hAddr⟩ hinv.hWs ?_
  rw [hVal, val_encodeLE_w64]
  exact hCont

/-- Step a 64-bit `Op.load` from Origin 6 (`execveTableWords[idx]`). -/
private theorem wpOps_load_table_world {r : InitLibcRun} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState InitLibcUser} {tbl : List (BitVec 64)} {u : InitLibcUser}
    {idx : Nat} {F : SepProp}
    (hok : InitLibcRunOk r) (hinv : InitLibcMemInv r w tbl u)
    (hidx : idx < r.tableWords.length)
    (hAddr : (envGet env addrVar).as64 = r.sp0 + BitVec.ofNat 64 (8 * idx))
    (hCont : (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w64 (r.tableWords[idx]'hidx) :: env) k) :
    (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w64 addrVar :: rest) env k := by
  have ho : w.mem.origins[6]? = some (some ⟨.immut .discarded, ⟨r.sp0, r.tableBytes.length⟩⟩) := by
    rw [hinv.hOrigins]; rfl
  have hlen : r.tableBytes.length = 8 * r.tableWords.length :=
    ElfInitCore.length_flatMap_bytesLE8 r.tableWords
  have hle : 8 * idx + 8 ≤ r.tableBytes.length := by omega
  refine wpOps_load_world_erased (s := ⟨6, 8 * idx, 8⟩) ho
    ⟨rfl, ⟨.immut .discarded, ⟨r.sp0, r.tableBytes.length⟩⟩, ho, hok.nw_table, hle, hAddr⟩
    hinv.hWs ?_
  have hRead : w.mem.readSlice ⟨6, 8 * idx, 8⟩ = leBytes64 (r.tableWords[idx]'hidx) := by
    unfold MemState.readSlice
    rw [hinv.hTable, InitLibcRun.tableBytes, flatMap_bytesLE8_eq_leBytes64]
    exact readSlice_flatMap_leBytes64 r.tableWords idx hidx
  rw [hRead, val_decodeLE_w64_leBytes64]
  exact hCont

/-- Step an 8-bit `Op.load` from Origin 7 (`(r.s0 ++ [0#8])[idx]`). -/
private theorem wpOps_load_argv0_world {r : InitLibcRun} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState InitLibcUser} {tbl : List (BitVec 64)} {u : InitLibcUser}
    {idx : Nat} {F : SepProp}
    (hok : InitLibcRunOk r) (hinv : InitLibcMemInv r w tbl u)
    (hidx : idx < (r.s0 ++ [0#8]).length)
    (hAddr : (envGet env addrVar).as64 = r.argv0Ptr + BitVec.ofNat 64 idx)
    (hCont : (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (.int .w8 ((r.s0 ++ [0#8])[idx]'hidx) :: env) k) :
    (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k := by
  have ho : w.mem.origins[7]? =
      some (some ⟨.immut .discarded, ⟨r.argv0Ptr, (r.s0 ++ [0#8]).length⟩⟩) := by
    rw [hinv.hOrigins]; rfl
  refine wpOps_load_world_erased (s := ⟨7, idx, 1⟩) ho
    ⟨rfl, ⟨.immut .discarded, ⟨r.argv0Ptr, (r.s0 ++ [0#8]).length⟩⟩, ho, hok.nw_argv0,
      Nat.succ_le_of_lt hidx, hAddr⟩ hinv.hWs ?_
  have hRead : w.mem.readSlice ⟨7, idx, 1⟩ = [(r.s0 ++ [0#8])[idx]'hidx] := by
    unfold MemState.readSlice
    rw [hinv.hArgv0, List.drop_eq_getElem_cons hidx]; rfl
  rw [hRead, val_decodeLE_w8_singleton]
  exact hCont

/-- Step a 64-bit `Op.store` into an 8-byte global origin (`0, 2, 3, 4, 5`). -/
private theorem wpOps_store_glob8_world {r : InitLibcRun} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState InitLibcUser} {tbl : List (BitVec 64)} {u : InitLibcUser}
    {oid : OriginId} {addr val : BitVec 64} {F : SepProp}
    (hinv : InitLibcMemInv r w tbl u)
    (ho : w.mem.origins[oid]? = some (some ⟨.mut, ⟨addr, 8⟩⟩))
    (hnw : addr.toNat + 8 ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = addr)
    (hVal : envGet env valVar = .int .w64 val)
    (hCont : (interpWorld r.userState
        (w.withMem (w.mem.writeSlice ⟨oid, 0, 8⟩ (leBytes64 val))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  refine wpOps_store_world_erased (s := ⟨oid, 0, 8⟩)
    ⟨⟨.mut, ⟨addr, 8⟩⟩, ho, rfl, hnw, Nat.le_refl 8⟩
    ⟨rfl, ⟨.mut, ⟨addr, 8⟩⟩, ho, hnw, Nat.le_refl 8, by simpa using hAddr⟩ hinv.hWs ?_
  rw [hVal, val_encodeLE_w64]
  exact hCont

/-- Step a 64-bit `Op.store` into Origin 1 (`__libc + off`, `off ∈ {8, 48}`). -/
private theorem wpOps_store_libc_world {r : InitLibcRun} {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {w : WorldState InitLibcUser} {tbl : List (BitVec 64)} {u : InitLibcUser}
    {off : Nat} {val : BitVec 64} {F : SepProp}
    (hok : InitLibcRunOk r) (hinv : InitLibcMemInv r w tbl u) (hoff : off + 8 ≤ libcAtom.size)
    (hAddr : (envGet env addrVar).as64 = r.pl.symAddr "__libc" + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = .int .w64 val)
    (hCont : (interpWorld r.userState
        (w.withMem (w.mem.writeSlice ⟨1, off, 8⟩ (leBytes64 val))) ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (interpWorld r.userState w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w64 addrVar valVar :: rest) env k := by
  have ho : w.mem.origins[1]? = some (some ⟨.mut, ⟨r.pl.symAddr "__libc", libcAtom.size⟩⟩) := by
    rw [hinv.hOrigins]; rfl
  refine wpOps_store_world_erased (s := ⟨1, off, 8⟩)
    ⟨⟨.mut, ⟨r.pl.symAddr "__libc", libcAtom.size⟩⟩, ho, rfl, hok.nw_libc, hoff⟩
    ⟨rfl, ⟨.mut, ⟨r.pl.symAddr "__libc", libcAtom.size⟩⟩, ho, hok.nw_libc, hoff, hAddr⟩
    hinv.hWs ?_
  rw [hVal, val_encodeLE_w64]
  exact hCont

/-- Extract and re-pack `interp st` for the 9-origin `postMemsetOrigins` table (used at
    `bl __init_tls` and final alloca/global reclamation). -/
private theorem interp_postMemset_eq {r : InitLibcRun} {st : MemState}
    (ho : st.origins = r.postMemsetOrigins) :
    interp (L := arm64V4Arch.logic) st =
      (ptsTo (r.pl.symAddr "__environ") .full (st.bytes 0) ∗
       ptsTo (r.pl.symAddr "__libc") .full (st.bytes 1) ∗
       ptsTo (r.pl.symAddr "__hwcap") .full (st.bytes 2) ∗
       ptsTo (r.pl.symAddr "__sysinfo") .full (st.bytes 3) ∗
       ptsTo (r.pl.symAddr "__progname_full") .full (st.bytes 4) ∗
       ptsTo (r.pl.symAddr "__progname") .full (st.bytes 5) ∗
       ptsTo r.sp0 .discarded (st.bytes 6) ∗
       ptsTo r.argv0Ptr .discarded (st.bytes 7) ∗
       ptsTo r.auxBase .full (st.bytes 8)) := by
  simp only [interp, ho, InitLibcRun.postMemsetOrigins, InitLibcRun.preMemsetOrigins,
    List.cons_append, List.nil_append, interpFrom, Kind.dq,
    arm64_logic_sepConj, arm64_logic_emp, arm64_logic_ptsTo, sepConj_emp]

private theorem interp_postMemset_eq_ipm {r : InitLibcRun} {st : MemState}
    (ho : st.origins = r.postMemsetOrigins) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) st =
      (ptsTo (r.pl.symAddr "__environ") .full (st.bytes 0) ∗
       ptsTo (r.pl.symAddr "__libc") .full (st.bytes 1) ∗
       ptsTo (r.pl.symAddr "__hwcap") .full (st.bytes 2) ∗
       ptsTo (r.pl.symAddr "__sysinfo") .full (st.bytes 3) ∗
       ptsTo (r.pl.symAddr "__progname_full") .full (st.bytes 4) ∗
       ptsTo (r.pl.symAddr "__progname") .full (st.bytes 5) ∗
       ptsTo r.sp0 .discarded (st.bytes 6) ∗
       ptsTo r.argv0Ptr .discarded (st.bytes 7) ∗
       ptsTo r.auxBase .full (st.bytes 8)) :=
  interp_postMemset_eq ho

/-! ## 4. Context Projections, Callee V4 Specs, & Whole-Atom `NoTpidrWith` Lowering -/

private theorem initLibcCtx_init_libc (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded init_libcAtom pl :=
  sepConj_elim_left _ _

private theorem initLibcCtx_memset (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded memsetAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _)

private theorem initLibcCtx_init_tls (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded init_tlsAtom pl ∗ CodeAtomLoaded copy_tlsAtom pl ∗
      CodeAtomLoaded init_tpAtom pl ∗ CodeAtomLoaded set_thread_areaAtom pl ∗
      GotSlotFrozen pl (.sym "_DYNAMIC" true) :=
  Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (sepConj_mono_right _ (sepConj_elim_right _ _))))))

private theorem initLibcCtx_init_ssp (pl : LinkPlacement) :
    initLibcCtx pl ⊢ CodeAtomLoaded init_sspAtom pl :=
  Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
    (Entails.trans (sepConj_elim_right _ _) (Entails.trans (sepConj_elim_right _ _)
      (Entails.trans (sepConj_elim_right _ _)
        (Entails.trans (sepConj_elim_right _ _) (sepConj_elim_left _ _))))))

private theorem ptsTo_entails_exists_len {addr : BitVec 64} {bs : List (BitVec 8)} {sz : Nat}
    (hlen : bs.length = sz) :
    ptsTo addr .full bs ⊢ ∃ₛ out, ⌜out.length = sz⌝ ∗ ptsTo addr .full out :=
  Entails.trans (pure_sepConj_intro_left hlen Entails.rfl)
    (sepExists_intro (fun out => ⌜out.length = sz⌝ ∗ ptsTo addr .full out) bs)

private theorem pack_initLibcGlobalsPost (pl : LinkPlacement)
    {environBs hwcapBs sysinfoBs progFullBs progBs libcBs : List (BitVec 8)}
    (henv : environBs.length = environAtom.size) (hhw : hwcapBs.length = hwcapAtom.size)
    (hsys : sysinfoBs.length = sysinfoAtom.size) (hpf : progFullBs.length = progname_fullAtom.size)
    (hp : progBs.length = prognameAtom.size) (hlibc : libcBs.length = libcAtom.size) :
    ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
      ptsTo (pl.symAddr "__environ") .full environBs ∗ ptsTo (pl.symAddr "__hwcap") .full hwcapBs ∗
      ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
      ptsTo (pl.symAddr "__progname_full") .full progFullBs ∗
      ptsTo (pl.symAddr "__progname") .full progBs ∗ ptsTo (pl.symAddr "__libc") .full libcBs) ⊢
      initLibcGlobalsPost pl := by
  unfold initLibcGlobalsPost
  exact sepConj_mono Entails.rfl (sepConj_mono (ptsTo_entails_exists_len henv)
    (sepConj_mono (ptsTo_entails_exists_len hhw) (sepConj_mono (ptsTo_entails_exists_len hsys)
      (sepConj_mono (ptsTo_entails_exists_len hpf)
        (sepConj_mono (ptsTo_entails_exists_len hp) (ptsTo_entails_exists_len hlibc))))))

private theorem unpack_initLibcGlobalsInit (pl : LinkPlacement) (hpl : MuslInitLibcPlacement pl) :
    initLibcGlobalsInit pl ⊢
      ∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
        ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
        BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl := by
  unfold initLibcGlobalsInit RWDataAtomInit
  rw [← hpl.default_stacksize_sym, sepExists_sepConj_left]
  refine sepExists_mono fun stackSzBs => ?_; rw [sepConj_assoc]
  refine pure_sepConj_elim_left fun hreal => ?_
  rw [hpl.environ_sym, hpl.hwcap_sym, hpl.sysinfo_sym,
    hpl.progname_full_sym, hpl.progname_sym, hpl.libc_sym]
  dsimp only [BssDataAtomInit]
  exact pure_sepConj_intro_left (dataAtomRealizesSlice_bounds hreal).1 (by sep_cancel)

/-- V4 callee spec for `memset(dst, c, n)` (`ccId = 1`, `stackNeed = 16`). -/
private def initLibcMemsetV4Spec : V4CallSpec SepProp where
  cc := 1
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 _, .int .w64 n] =>
        ⌜dst.toNat + n.toNat ≤ 2 ^ 64⌝ ∗ ptsToUninit dst n.toNat
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 c, .int .w64 n], [.int .w64 ret] =>
        ptsTo dst .full (List.replicate n.toNat (c.truncate 8)) ∗ ⌜ret = dst⌝
    | _, _ => ⌜False⌝

/-- V4 callee spec for `__init_tls(aux)` (`ccId = 2`, `stackNeed = 80`). -/
private def initLibcTlsV4Spec (pl : LinkPlacement)
    (oldTp phdrAddr phnum : BitVec 64)
    (auxBytes phdrBytes stackSzBs libcBs sysinfoBs : Bytes) : V4CallSpec SepProp where
  cc := 2
  pre := fun args =>
    match args with
    | [.int .w64 auxPtr] =>
        ⌜48 ≤ auxBytes.length ∧
          auxPtr.toNat + auxBytes.length ≤ 2 ^ 64 ∧
          word64OfBytesLE auxBytes 0x18 = phdrAddr ∧
          word64OfBytesLE auxBytes 0x20 = 56#64 ∧
          word64OfBytesLE auxBytes 0x28 = phnum ∧
          phdrBytes.length = 56 * phnum.toNat ∧
          phdrAddr.toNat + 56 * phnum.toNat ≤ 2 ^ 64 ∧
          (∀ i < phnum.toNat, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32) ∧
          (pl.atomAddr builtin_tlsAtom.id).toNat + Pure.builtinTlsBytes ≤ 2 ^ 64 ∧
          stackSzBs.length = default_stacksizeAtom.size ∧
          libcBs.length = libcAtom.size ∧
          AtomSep.Pure.readSlice libcBs 0x10 8 = leBytes64 0#64 ∧
          AtomSep.Pure.readSlice libcBs 0x28 8 = leBytes64 0#64 ∧
          sysinfoBs.length = sysinfoAtom.size⌝ ∗
        ptsTo auxPtr .full auxBytes ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
        ptsTo (pl.symAddr "__libc") .full libcBs ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs ∗
        BssDataAtomInit main_tlsAtom pl ∗
        BssDataAtomInit builtin_tlsAtom pl ∗
        tpidrOwn .full oldTp
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 auxPtr], [] =>
        ErrnoOwn ∗
        ptsTo auxPtr .full auxBytes ∗
        ptsTo phdrAddr .discarded phdrBytes ∗
        (∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
          ptsTo (pl.symAddr "__default_stacksize") .full stackSzOut) ∗
        ptsTo (pl.symAddr "__libc") .full
          (AtomSep.Pure.writeSlice
            (AtomSep.Pure.writeSlice libcBs 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64))
            0 [1#8]) ∗
        ptsTo (pl.symAddr "__sysinfo") .full sysinfoBs
    | _, _ => ⌜False⌝

/-- Shallow `CallSummary` for no-op `__init_ssp(x0)` (`ccId = 2`, `stackNeed = 0`). -/
private def initLibcSspSummary : CallSummary Arm64.RegWidth where
  params := []
  consumed := []
  pre := fun _ _ _ => True
  post := fun _ _ _ rets outs fresh => rets = [] ∧ outs = [] ∧ fresh = []

/-- Whole-atom `Arm64EnvCtx` for `initLibc_l1` (all 3 callees + 7 symbols). -/
private def initLibcEnvCtx (pl : LinkPlacement) (oldTp phdrAddr : BitVec 64)
    (phnum : Nat) (phdrBytes : Bytes) : Arm64EnvCtx where
  symAddr := fun
    | 1 => pl.symAddr "__environ"
    | 2 => pl.symAddr "__libc"
    | 3 => pl.symAddr "__hwcap"
    | 4 => pl.symAddr "__sysinfo"
    | 5 => pl.atomAddr str1_1_off0AtomId
    | 6 => pl.symAddr "__progname_full"
    | 7 => pl.symAddr "__progname"
    | _ => 0#64
  calls := fun sym cc spec =>
    (sym = 0 ∧ cc = 1 ∧ spec = initLibcMemsetV4Spec) ∨
    (sym = 8 ∧ cc = 2 ∧ ∃ auxBytes stackSzBs libcBs sysinfoBs,
      spec = initLibcTlsV4Spec pl oldTp phdrAddr (BitVec.ofNat 64 phnum)
        auxBytes phdrBytes stackSzBs libcBs sysinfoBs) ∨
    (sym = 9 ∧ cc = 2 ∧ ∃ st : MemState,
      spec = V4CallSpec.ofShallowSummaryAt 2 initLibcSspSummary st [])
  callsInd := fun _ _ _ => False
  callConvs := initLibc_ccTable

private theorem initLibc_liveVeneers (pl : LinkPlacement) (hpl : MuslInitLibcPlacement pl) :
    initLibcCtx pl ⊢ AtomLiveVeneersLoaded init_libcAtom initLibc_hints pl := by
  refine Entails.trans (affine_elim _) (atomLiveVeneersLoaded_of_relocs fun r hr hkind _ => ?_)
  have hOff : ∀ r ∈ init_libcAtom.relocs,
      (r.kind = .call26 ∨ r.kind = .jump26) →
      r.offset = 40 ∨ r.offset = 224 ∨ r.offset = 232 := by decide
  rcases hOff r hr hkind with h | h | h <;> rw [h]
  · exact hpl.ven_memset
  · exact hpl.ven_init_tls
  · exact hpl.ven_init_ssp

/-- Single whole-atom `NoTpidrWith` lowering certificate for `initLibc_l1` (`stackNeed = 480`). -/
private theorem initLibc_lowerSound (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (oldTp phdrAddr : BitVec 64) (phnum : Nat) (phdrBytes : Bytes)
    (hpl : MuslInitLibcPlacement pl) :
    Arm64AbiLowerSoundTermNoTpidrWith onExit (pl.atomAddr init_libcAtom.id) (initLibcCtx pl)
      (initLibcEnvCtx pl oldTp phdrAddr phnum phdrBytes) initLibc_cc 480 .sysv
      (FrameChunksAbLayout 400 initLibc_hints.chunks) initLibc_l1 := by
  refine arm64AtomBridge_abiLowerSoundTermNoTpidrWith_liveVeneers
    onExit init_libcAtom pl (initLibcCtx pl) initLibc_ccTable initLibc_cc
    initLibc_hints initLibc_l1 (initLibcEnvCtx pl oldTp phdrAddr phnum phdrBytes)
    80 (fun d => d.stackNeed) rfl (fun _ h => h) rfl
    (initLibcCtx_init_libc pl) (initLibc_liveVeneers pl hpl) initLibc_atom_ok
    (by intro d hd; simp [initLibc_hints] at hd; rcases hd with rfl | rfl | rfl <;> decide)
    (fun desc calleeCc sig spec hMem hLu hSig hCall => ?_)
    (by
      intro desc hMem
      simp only [initLibc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [initLibcEnvCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase])
    (hSyms := by
      intro desc hMem
      simp only [initLibc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
      subst hMem
      simp [initLibcEnvCtx, LinkPlacement.resolveTarget, LinkPlacement.targetBase, str1_1_off0AtomId])
  · simp only [initLibc_hints, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl
    · -- `memset` (`sym = 0, ccId = 1, stackNeed = 16`)
      dsimp only at hLu hSig hCall
      have hSpec : spec = initLibcMemsetV4Spec := by
        dsimp only [initLibcEnvCtx] at hCall
        rcases hCall with ⟨_, _, rfl⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · rfl
        · cases h0
        · cases h0
      subst hSpec
      have hCc : calleeCc = aapcs64CallConv 3 1 0 0 false := by
        have := Option.some.inj hLu; rw [← this]; rfl
      subst hCc
      refine ⟨rfl, ?_⟩
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (abiSpec := memsetUninitSpec)
        (Nat.le_refl 16) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        ((memset_uninit_sym_ok (onExit := onExit) hpl.memset_sym).mono_ctx (initLibcCtx_memset pl))
    · -- `__init_tls` (`sym = 8, ccId = 2, stackNeed = 80`)
      dsimp only at hLu hSig hCall
      obtain ⟨auxBytes, stackSzBs, libcBs, sysinfoBs, rfl⟩ :
          ∃ auxBytes stackSzBs libcBs sysinfoBs,
            spec = initLibcTlsV4Spec pl oldTp phdrAddr (BitVec.ofNat 64 phnum)
              auxBytes phdrBytes stackSzBs libcBs sysinfoBs := by
        dsimp only [initLibcEnvCtx] at hCall
        rcases hCall with ⟨h0, _⟩ | ⟨_, _, h⟩ | ⟨h0, _⟩
        · cases h0
        · exact h
        · cases h0
      have hCc : calleeCc = aapcs64CallConv 1 0 0 0 false := by
        have := Option.some.inj hLu; rw [← this]; rfl
      subst hCc
      refine ⟨rfl, ?_⟩
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      exact ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig
        (abiSpec := staticInitTlsSpec pl oldTp phdrAddr (BitVec.ofNat 64 phnum)
          .full auxBytes .discarded phdrBytes stackSzBs libcBs .full sysinfoBs)
        (Nat.le_refl 80)
        (fun _ => Entails.refl _) (fun _ _ => Entails.refl _)
        ((init_tls_sym_ok (onExit := onExit) oldTp phdrAddr (BitVec.ofNat 64 phnum)
          .full auxBytes .discarded phdrBytes stackSzBs libcBs .full sysinfoBs
          hpl.init_tls_sym hpl.copy_tls_sym hpl.init_tp_sym hpl.set_tp_sym
          hpl.ven_copy_tls hpl.ven_init_tp hpl.ven_set_tp).mono_ctx (initLibcCtx_init_tls pl))
    · -- `__init_ssp` (`sym = 9, ccId = 2, stackNeed = 0`, `CallSummary`)
      dsimp only at hLu hSig hCall
      obtain ⟨st, rfl⟩ : ∃ st : MemState,
          spec = V4CallSpec.ofShallowSummaryAt 2 initLibcSspSummary st [] := by
        dsimp only [initLibcEnvCtx] at hCall
        rcases hCall with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, _, h⟩
        · cases h0
        · cases h0
        · exact h
      have hCc : calleeCc = aapcs64CallConv 1 0 0 0 false := by
        have := Option.some.inj hLu; rw [← this]; rfl
      subst hCc
      refine ⟨hpl.ndef_init_ssp, ?_⟩
      simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
      have hFrame := AbiCallOk.frame (interp (L := AtomSep.IPM.instIpmLogicAtomSep) st)
        ((init_ssp_sym_ok (onExit := onExit) hpl.init_ssp_sym).mono_ctx (initLibcCtx_init_ssp pl))
      refine ProofLib.Arm64.V4.Bridges.fnSpecAt_of_abiCallOk_v4 hSig (Nat.le_refl 0)
        (fun _ => ?_) (fun _ _ => ?_) hFrame
      · dsimp only [V4CallSpec.ofShallowSummaryAt, AbiSpec.frame, dummyNoopSpec]
        exact Entails.trans (sepConj_elim_right _ _) (by sep_perm)
      · dsimp only [V4CallSpec.ofShallowSummaryAt, AbiSpec.frame, dummyNoopSpec]
        rw [emp_sepConj]
        refine Entails.trans ?_ (sepExists_intro _ ([] : List Bytes))
        refine Entails.trans ?_ (sepExists_intro _ ([] : List (Origin × Bytes)))
        exact pure_sepConj_intro_left ⟨rfl, rfl, rfl⟩ (Entails.refl _)

/-! ## 5. `RegionLiftTerm` Proofs for `initLibc_l1` (Blocks 0–18) -/

/-- Postcondition for `initLibc_l1` (`|==> (allocaRes ∗ initLibcSpec.post)`). -/
private def initLibcFinalPost (r : InitLibcRun) (ab : AllocaId → BitVec 64) (_rets : List Val) :
    SepProp :=
  |==> (allocaRes initLibc_l1.allocas ab ∗
    ErrnoOwn ∗ ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr ∗
    ptsTo r.phdrAddr .discarded r.phdrBytes ∗ initLibcGlobalsPost r.pl)

/-- Region G (Blocks 14–16–18): `bl __init_tls`, `bl __init_ssp` (`CallSummary`), non-SUID fast
    exit (`uid = euid`, `gid = egid`, `AT_SECURE = 0`), alloca reclaim & return. -/
private theorem initLibc_region_tail {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hok : InitLibcRunOk r) (hAb0 : ab 0 = r.ab0) :
    RegionLiftTerm arm64V4Arch .erased
      (initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes) { tlsBase := 0#64 }
      initLibc_l1 ab (initLibcFinalPost r ab) (initLibcFinalPost r ab) onExit
      r.userState { entry := 14, bodyBlocks := [14, 15, 16, 18], exits := [] }
      (fun largs w => largs = [] ∧ InitLibcMemInv r w r.tblFinal .postMemset)
      (fun _ _ _ => False) := by
  let envCtx := initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes
  let post := initLibcFinalPost r ab
  intro largs w F ⟨rfl, hinv⟩ _
  simp only [arm64_logic_entails, arm64_logic_sepConj]
  obtain ⟨htbl_len, htbl3, htbl4, htbl5, _, htbl_uid, htbl_gid, htbl_sec⟩ :=
    aux_table_slots_of_valid r.phdrAddr r.phnum r.entryAddr hok.hv
  have hAuxLen : 48 ≤ (r.tblFinal.flatMap leBytes64).length := by
    rw [flatMap_leBytes64_length, htbl_len]; decide
  have hAuxBound : r.auxBase.toNat + (r.tblFinal.flatMap leBytes64).length ≤ 2 ^ 64 := by
    rw [flatMap_leBytes64_length, htbl_len]; exact hok.nw_aux
  have hAux18 : word64OfBytesLE (r.tblFinal.flatMap leBytes64) 0x18 = r.phdrAddr := by
    simpa using (word64OfBytesLE_flatMap_leBytes64 r.tblFinal 3 (by rw [htbl_len]; decide)).trans htbl3
  have hAux20 : word64OfBytesLE (r.tblFinal.flatMap leBytes64) 0x20 = 56#64 := by
    simpa using (word64OfBytesLE_flatMap_leBytes64 r.tblFinal 4 (by rw [htbl_len]; decide)).trans htbl4
  have hAux28 : word64OfBytesLE (r.tblFinal.flatMap leBytes64) 0x28 = BitVec.ofNat 64 r.phnum := by
    simpa using (word64OfBytesLE_flatMap_leBytes64 r.tblFinal 5 (by rw [htbl_len]; decide)).trans htbl5
  have hphnum_toNat : (BitVec.ofNat 64 r.phnum).toNat = r.phnum := by
    simp [Nat.mod_eq_of_lt hok.hphnum_lt]
  have hlibc_len : (w.mem.bytes 1).length = libcAtom.size :=
    hinv.hWs 1 ⟨.mut, ⟨r.pl.symAddr "__libc", libcAtom.size⟩⟩ (by rw [hinv.hOrigins]; rfl)
  have hsys_len : (w.mem.bytes 3).length = sysinfoAtom.size :=
    hinv.hWs 3 ⟨.mut, ⟨r.pl.symAddr "__sysinfo", sysinfoAtom.size⟩⟩ (by rw [hinv.hOrigins]; rfl)
  -- Block 14: `bl __init_tls(r.auxBase)`
  wp_erased_enter
  wp_erased_steps
  let tlsSpec := initLibcTlsV4Spec r.pl r.oldTp r.phdrAddr (BitVec.ofNat 64 r.phnum)
    (r.tblFinal.flatMap leBytes64) r.phdrBytes r.stackSzBs (w.mem.bytes 1) (w.mem.bytes 3)
  have hCallTls : envCtx.calls 8 2 tlsSpec :=
    Or.inr (Or.inl ⟨rfl, rfl, r.tblFinal.flatMap leBytes64, r.stackSzBs,
      w.mem.bytes 1, w.mem.bytes 3, rfl⟩)
  let tlsFrame : SepProp :=
    ptsTo (r.pl.symAddr "__environ") .full (w.mem.bytes 0) ∗
    ptsTo (r.pl.symAddr "__hwcap") .full (w.mem.bytes 2) ∗
    ptsTo (r.pl.symAddr "__progname_full") .full (w.mem.bytes 4) ∗
    ptsTo (r.pl.symAddr "__progname") .full (w.mem.bytes 5) ∗
    ptsTo r.sp0 .discarded (w.mem.bytes 6) ∗
    ptsTo r.argv0Ptr .discarded (w.mem.bytes 7) ∗
    ptsToUninit r.ab0 48 ∗
    ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr ∗ F
  wp_erased_call hCallTls with tlsFrame
  · dsimp only [tlsSpec, initLibcTlsV4Spec, tlsFrame, interpWorld,
      ipm_atomsep_sepConj, arm64_logic_sepConj]
    rw [hinv.hUser, interp_postMemset_eq hinv.hOrigins, hinv.hAux, hAb0]
    dsimp only [InitLibcRun.userState]
    refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left
      ⟨hAuxLen, hAuxBound, hAux18, hAux20, hAux28,
       by rw [hphnum_toNat]; exact hok.hphdr_len,
       by rw [hphnum_toNat]; exact hok.hphdr_bound,
       by rw [hphnum_toNat]; exact hok.hno_tls,
       hok.hbuiltin_bound, hok.hstack_len, hlibc_len, hinv.hLibc16, hinv.hLibc40, hsys_len⟩
      (Entails.refl _)))
    sep_perm
  · intro rets
    rcases rets with _ | ⟨_, _⟩
    · dsimp only [tlsSpec, initLibcTlsV4Spec, tlsFrame]
      let libcFinal := AtomSep.Pure.writeSlice
        (AtomSep.Pure.writeSlice (w.mem.bytes 1) 0x18 (leBytes64 0xe0#64 ++ leBytes64 8#64)) 0 [1#8]
      let w1 : WorldState InitLibcUser := ⟨w.mem.writeOrigin 1 libcFinal, .postTls⟩
      have hlibcFinal_len : libcFinal.length = libcAtom.size := by
        have hcsz : libcAtom.size = 104 := rfl
        have h1 : (AtomSep.Pure.writeSlice (w.mem.bytes 1) 0x18
            (leBytes64 0xe0#64 ++ leBytes64 8#64)).length = (w.mem.bytes 1).length :=
          AtomSep.Pure.writeSlice_length (by simp [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz])
        dsimp only [libcFinal]
        rw [AtomSep.Pure.writeSlice_length (by rw [h1, hlibc_len, hcsz]; decide), h1, hlibc_len]
      have hinv1 : InitLibcMemInv r w1 r.tblFinal .postTls := by
        have hws1 : (w.mem.writeOrigin 1 libcFinal).WellSized :=
          wellSized_writeOrigin hinv.hWs (by
            intro o ho; rw [hinv.hOrigins] at ho
            simp [InitLibcRun.postMemsetOrigins, InitLibcRun.preMemsetOrigins] at ho
            subst ho; exact hlibcFinal_len)
        refine ⟨hinv.hOrigins, hws1, rfl, hinv.hTable, hinv.hArgv0, hinv.hAux, hinv.hTblLen,
          ?_, ?_⟩
        · -- Not used after `__init_tls`, preserved trivially as `readSlice` at 0x10
          have hcsz : libcAtom.size = 104 := rfl
          have h1 : (AtomSep.Pure.writeSlice (w.mem.bytes 1) 0x18
              (leBytes64 0xe0#64 ++ leBytes64 8#64)).length = 104 := by
            rw [AtomSep.Pure.writeSlice_length (by simp [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]),
              hlibc_len, hcsz]
          change AtomSep.Pure.readSlice libcFinal 0x10 8 = leBytes64 0#64
          dsimp only [libcFinal]
          rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [h1]; decide) (Or.inr (by decide)),
              AtomSep.Pure.readSlice_writeSlice_disjoint
                (by simp [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]) (Or.inl (by decide))]
          exact hinv.hLibc16
        · have hcsz : libcAtom.size = 104 := rfl
          have h1 : (AtomSep.Pure.writeSlice (w.mem.bytes 1) 0x18
              (leBytes64 0xe0#64 ++ leBytes64 8#64)).length = 104 := by
            rw [AtomSep.Pure.writeSlice_length (by simp [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]),
              hlibc_len, hcsz]
          change AtomSep.Pure.readSlice libcFinal 0x28 8 = leBytes64 0#64
          dsimp only [libcFinal]
          rw [AtomSep.Pure.readSlice_writeSlice_disjoint (by rw [h1]; decide) (Or.inr (by decide)),
              AtomSep.Pure.readSlice_writeSlice_disjoint
                (by simp [AtomSep.Pure.leBytes64_length, hlibc_len, hcsz]) (Or.inr (by decide))]
          exact hinv.hLibc40
      -- Re-pack post-TLS state back into `interpWorld r.userState w1 ∗ F`
      have hInterpW1 := interp_postMemset_eq_ipm hinv1.hOrigins
      dsimp only [w1] at hInterpW1
      refine Entails.trans (Q := interpWorld r.userState w1 ∗ F) ?_ ?_
      · dsimp only [interpWorld, InitLibcRun.userState, ipm_atomsep_sepConj, arm64_logic_sepConj]
        rw [hInterpW1]
        dsimp only [w1, MemState.writeOrigin, libcFinal, InitLibcRun.auxBase]
        simp only [beq_iff_eq, Nat.reduceEqDiff, ↓reduceIte, hinv.hAux, hAb0]
        sep_perm
      -- Load `aux[25]` (`ab 0 + 248`) and call `bl __init_ssp` via `wpOps_call_shallow_erased`
      wp_erased_steps
      refine wpOps_load_aux_world hok hinv1 (idx := 25) (by decide)
        (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
      have hCallSsp : envCtx.calls 9 2
          (V4CallSpec.ofShallowSummaryAt 2 initLibcSspSummary w1.mem []) :=
        Or.inr (Or.inr ⟨rfl, rfl, w1.mem, rfl⟩)
      -- Frame `w1.user` around `wpOps_call_shallow_erased`
      simp only [interpWorld, ipm_atomsep_sepConj]
      rw [sepConj_assoc]
      refine wpOps_call_shallow_erased (S := initLibcSspSummary) (st := w1.mem) (σ := [])
        hCallSsp (InstOk.of_all_immut (S := initLibcSspSummary) rfl rfl rfl) trivial
        fun rets' outs fresh hpost => ?_
      obtain ⟨rfl, rfl, rfl⟩ := hpost
      dsimp only [MemState.applyCall, MemState.applyWrites, MemState.applyConsumed,
        MemState.applyFresh, List.reverse_nil, List.nil_append]
      rw [← sepConj_assoc]
      change (interpWorld r.userState w1 ∗ F) ⊢ _
      -- Non-SUID check 1: `aux[11]` vs `aux[12]` (offsets 136, 144 from `ab 0`)
      wp_erased_steps
      refine wpOps_load_aux_world hok hinv1 (idx := 11) (by decide)
        (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
      wp_erased_steps
      refine wpOps_load_aux_world hok hinv1 (idx := 12) (by decide)
        (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
      wp_erased_steps
      rw [htbl_uid, BitVec.sub_self]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 15: Non-SUID check 2: `aux[13]` vs `aux[14]` (offsets 152, 160 from `ab 0`)
      wp_erased_enter
      wp_erased_steps
      refine wpOps_load_aux_world hok hinv1 (idx := 13) (by decide)
        (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
      wp_erased_steps
      refine wpOps_load_aux_world hok hinv1 (idx := 14) (by decide)
        (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
      wp_erased_steps
      rw [htbl_gid, BitVec.sub_self]
      simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      -- Block 16: Non-SUID check 3: `aux[23] == 0` (offset 232 from `ab 0`)
      wp_erased_enter
      wp_erased_steps
      refine wpOps_load_aux_world hok hinv1 (idx := 23) (by decide)
        (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
      wp_erased_steps
      rw [htbl_sec]
      simp only [beq_self_eq_true, ↓reduceIte]
      -- Block 18: `Term.ret []` — reclaim `aux[38]` alloca and pack `initLibcGlobalsPost`
      wp_erased_enter
      wp_erased_steps
      dsimp only [post, initLibcFinalPost, interpWorld, InitLibcRun.userState, w1,
        allocaRes, allocaResAux, initLibc_l1, ipm_atomsep_sepConj, arm64_logic_sepConj]
      rw [hInterpW1, hAb0, sepConj_emp]
      have hlen0 : (w1.mem.bytes 0).length = environAtom.size :=
        hinv1.hWs 0 ⟨.mut, ⟨r.pl.symAddr "__environ", environAtom.size⟩⟩ (by rw [hinv1.hOrigins]; rfl)
      have hlen1 : (w1.mem.bytes 1).length = libcAtom.size :=
        hinv1.hWs 1 ⟨.mut, ⟨r.pl.symAddr "__libc", libcAtom.size⟩⟩ (by rw [hinv1.hOrigins]; rfl)
      have hlen2 : (w1.mem.bytes 2).length = hwcapAtom.size :=
        hinv1.hWs 2 ⟨.mut, ⟨r.pl.symAddr "__hwcap", hwcapAtom.size⟩⟩ (by rw [hinv1.hOrigins]; rfl)
      have hlen3 : (w1.mem.bytes 3).length = sysinfoAtom.size :=
        hinv1.hWs 3 ⟨.mut, ⟨r.pl.symAddr "__sysinfo", sysinfoAtom.size⟩⟩ (by rw [hinv1.hOrigins]; rfl)
      have hlen4 : (w1.mem.bytes 4).length = progname_fullAtom.size :=
        hinv1.hWs 4 ⟨.mut, ⟨r.pl.symAddr "__progname_full", progname_fullAtom.size⟩⟩
          (by rw [hinv1.hOrigins]; rfl)
      have hlen5 : (w1.mem.bytes 5).length = prognameAtom.size :=
        hinv1.hWs 5 ⟨.mut, ⟨r.pl.symAddr "__progname", prognameAtom.size⟩⟩
          (by rw [hinv1.hOrigins]; rfl)
      have hlen8 : (w1.mem.bytes 8).length = 304 :=
        hinv1.hWs 8 ⟨.mut, ⟨r.auxBase, 304⟩⟩ (by rw [hinv1.hOrigins]; rfl)
      have hReclaim : (ptsToUninit r.ab0 48 ∗ ptsTo r.auxBase .full (w1.mem.bytes 8)) ⊢
          |==> (⌜r.ab0.toNat + 352 ≤ 2 ^ 64⌝ ∗ ptsToUninit r.ab0 352) := by
        refine Entails.trans (sepConj_mono_right _ (stackFrame_ptsTo_to_uninit_len hlen8)) ?_
        refine Entails.trans (bupd_frame_l _ _) (bupd_mono ?_)
        refine pure_sepConj_intro_left hok.nw_ab0 ?_
        exact Entails.of_eq (ptsToUninit_split r.ab0 48 304 (by decide)).symm
      refine Entails.trans (Q :=
        (ptsToUninit r.ab0 48 ∗ ptsTo r.auxBase .full (w1.mem.bytes 8)) ∗
        (ErrnoOwn ∗ ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr ∗
         ptsTo r.phdrAddr .discarded r.phdrBytes ∗
         ((∃ₛ stackSzOut, ⌜stackSzOut.length = default_stacksizeAtom.size⌝ ∗
             ptsTo (r.pl.symAddr "__default_stacksize") .full stackSzOut) ∗
          ptsTo (r.pl.symAddr "__environ") .full (w1.mem.bytes 0) ∗
          ptsTo (r.pl.symAddr "__hwcap") .full (w1.mem.bytes 2) ∗
          ptsTo (r.pl.symAddr "__sysinfo") .full (w1.mem.bytes 3) ∗
          ptsTo (r.pl.symAddr "__progname_full") .full (w1.mem.bytes 4) ∗
          ptsTo (r.pl.symAddr "__progname") .full (w1.mem.bytes 5) ∗
          ptsTo (r.pl.symAddr "__libc") .full (w1.mem.bytes 1)))) ?_ ?_
      · sep_cancel
      · refine Entails.trans (sepConj_mono hReclaim
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
            (pack_initLibcGlobalsPost r.pl hlen0 hlen2 hlen3 hlen4 hlen5 hlen1))))) ?_
        refine Entails.trans (bupd_frame_r _ _) (bupd_mono (by sep_perm))
    · dsimp only [tlsSpec, initLibcTlsV4Spec]
      exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)

/-- Region F (Blocks 11–13): `regionLiftTerm_loop` for the `argv[0]` basename `'/'` scan over
    immutable Origin 7 (`r.s0 ++ [0#8]`), updating `__progname` (Origin 5) on every `'/'`. -/
private theorem initLibc_region_basename_loop {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hok : InitLibcRunOk r) :
    RegionLiftTerm arm64V4Arch .erased
      (initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes) { tlsBase := 0#64 }
      initLibc_l1 ab (initLibcFinalPost r ab) (initLibcFinalPost r ab) onExit
      r.userState { entry := 12, bodyBlocks := [11, 12, 13], exits := [14] }
      (fun largs w =>
        InitLibcMemInv r w r.tblFinal .postMemset ∧
        ∃ idx : Nat, idx ≤ r.s0.length ∧
          largs = [.int .w64 (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64),
            .int .w64 (r.argv0Ptr + BitVec.ofNat 64 idx)])
      (fun b largs w => b = 14 ∧ largs = [] ∧ InitLibcMemInv r w r.tblFinal .postMemset) := by
  let inv : List Val → WorldState InitLibcUser → Prop := fun largs w =>
    InitLibcMemInv r w r.tblFinal .postMemset ∧
    ∃ idx : Nat, idx ≤ r.s0.length ∧
      largs = [.int .w64 (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64),
        .int .w64 (r.argv0Ptr + BitVec.ofNat 64 idx)]
  let meas : List Val → WorldState InitLibcUser → Nat := fun largs _ =>
    match largs with
    | [_, .int .w64 ptr] => r.s0.length - (ptr - r.argv0Ptr).toNat
    | _ => 0
  refine regionLiftTerm_loop inv meas
    (fun b largs w => b = 14 ∧ largs = [] ∧ InitLibcMemInv r w r.tblFinal .postMemset)
    fun m largs w F ⟨⟨hinv, idx, hle, hargs⟩, hm⟩ hExit => ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
  subst hargs
  have hltLen : idx < (r.s0 ++ [0#8]).length := by simp; omega
  have hs0_lt : r.s0.length < 2 ^ 64 := by have := hok.nw_argv0; simp at this; omega
  have hidx64 : idx < 2 ^ 64 := by omega
  have hmEq : r.s0.length - idx = m := by
    simp only [meas, bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hidx64] at hm
    exact hm
  have hNextPtr : r.argv0Ptr + BitVec.ofNat 64 idx + 1#64 = r.argv0Ptr + BitVec.ofNat 64 (idx + 1) := by
    rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  -- Block 12: load `(r.s0 ++ [0#8])[idx]`, check `== 0x2f`
  wp_erased_enter
  wp_erased_steps
  refine wpOps_load_argv0_world hok hinv hltLen
    (by
      change (r.argv0Ptr + BitVec.ofNat 64 idx + 1#64) + 0xffffffffffffffff#64 = _
      exact bv64_add_one_add_neg_one _) ?_
  wp_erased_steps
  let b := (r.s0 ++ [0#8])[idx]'hltLen
  by_cases hslash : (((b.zeroExtend 64).truncate 32 - 0x2f#32) == 0#32) = true
  · -- Byte is `'/'`: must have `idx < r.s0.length`, branch to Block 11, store `__progname`, loop
    have hlt : idx < r.s0.length := by
      by_cases hlt' : idx < r.s0.length
      · exact hlt'
      · have heq : idx = r.s0.length := by omega
        have hb0 : b = 0#8 := by
          dsimp only [b]; subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
        rw [hb0] at hslash
        exact absurd hslash (by decide)
    simp only [b] at hslash
    rw [ite_eq_left hslash]
    wp_erased_enter
    wp_erased_steps
    refine wpOps_store_glob8_world hinv (oid := 5) (addr := r.pl.symAddr "__progname")
      (val := r.argv0Ptr + BitVec.ofNat 64 idx + 1#64)
      (by rw [hinv.hOrigins]; rfl) hok.nw_prog
      (by
        change (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64) +
          (r.pl.symAddr "__progname" &&& 0xfff#64) = r.pl.symAddr "__progname"
        exact bv64_page_add_lo12 _)
      rfl ?_
    have hinv' := hinv.after_writeGlob8 (oid := 5) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (val := r.argv0Ptr + BitVec.ofNat 64 idx + 1#64)
    wp_erased_steps
    refine hExit 12 _ _ (by simp) (Or.inl ⟨rfl, ⟨hinv', idx + 1, by omega, by rw [hNextPtr]⟩, ?_⟩)
    rw [hNextPtr]
    simp only [meas, bv64_add_sub_cancel_left, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
    omega
  · -- Byte is not `'/'`: branch to Block 13, check `!= 0`
    simp only [b] at hslash
    rw [ite_eq_right hslash]
    wp_erased_enter
    wp_erased_steps
    by_cases heq : idx = r.s0.length
    · have hb0 : (r.s0 ++ [0#8])[idx]'hltLen = 0#8 := by
        subst heq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
      rw [hb0]
      simp only [show (((0#8 : BitVec 8).zeroExtend 64).truncate 32 != 0#32) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      exact hExit 14 [] w (by simp) (Or.inr ⟨by simp, rfl, rfl, hinv⟩)
    · have hlt : idx < r.s0.length := by omega
      have hb : (r.s0 ++ [0#8])[idx]'hltLen = r.s0[idx]'hlt := List.getElem_append_left hlt
      have hnz : r.s0[idx]'hlt ≠ 0#8 := fun h => hok.hs0_nn (h ▸ List.getElem_mem hlt)
      rw [hb, ite_eq_left (trunc32_zext64_zext8_ne_zero hnz)]
      refine hExit 12 _ w (by simp) (Or.inl ⟨rfl, ⟨hinv, idx + 1, by omega, by rw [hNextPtr]⟩, ?_⟩)
      rw [hNextPtr]
      simp only [meas, bv64_add_sub_cancel_left, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : idx + 1 < 2 ^ 64)]
      omega

/-- Region E (Blocks 7–8–10–11): writes `__hwcap`, optional `__sysinfo`, `__libc.page_size = 4096`,
    `__progname_full`, and initial `__progname`, exiting to Block 12. -/
private theorem initLibc_region_hwcap_progname {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hok : InitLibcRunOk r) (hAb0 : ab 0 = r.ab0) :
    RegionLiftTerm arm64V4Arch .erased
      (initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes) { tlsBase := 0#64 }
      initLibc_l1 ab (initLibcFinalPost r ab) (initLibcFinalPost r ab) onExit
      r.userState { entry := 7, bodyBlocks := [7, 8, 10, 11], exits := [12] }
      (fun largs w => largs = [.int .w64 r.argv0Ptr] ∧ InitLibcMemInv r w r.tblFinal .postMemset)
      (fun b largs w => b = 12 ∧ InitLibcMemInv r w r.tblFinal .postMemset ∧
        largs = [.int .w64 (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64),
          .int .w64 (r.argv0Ptr + BitVec.ofNat 64 0)]) := by
  let envCtx := initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes
  let post := initLibcFinalPost r ab
  intro largs w F ⟨hargs, hinv⟩ hExit
  subst hargs
  simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
  obtain ⟨htbl_len, _, _, _, htbl6, _, _, _⟩ :=
    aux_table_slots_of_valid r.phdrAddr r.phnum r.entryAddr hok.hv
  have hStep10 : ∀ (w1 : WorldState InitLibcUser),
      InitLibcMemInv r w1 r.tblFinal .postMemset →
      (interpWorld r.userState w1 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } initLibc_l1 ab post post onExit
          10 [.int .w64 r.argv0Ptr] := by
    intro w1 hinv1
    have hnz : (r.argv0Ptr == 0#64) = false := beq_eq_false_iff_ne.mpr hok.hargv0_nz
    -- Block 10: load `aux[31]` (`ab 0 + 296`), load `aux[6]` (`ab 0 + 96`), store `__libc + 48`,
    -- store `__progname_full`, branch to Block 11
    wp_erased_enter
    wp_erased_steps
    refine wpOps_load_aux_world hok hinv1 (idx := 31) (by decide)
      (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
    wp_erased_steps
    refine wpOps_load_aux_world hok hinv1 (idx := 6) (by decide)
      (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
    wp_erased_steps
    refine wpOps_store_libc_world hok hinv1 (off := 48) (val := 4096#64) (by decide)
      (by
        change ((r.pl.symAddr "__libc" + BitVec.ofInt 64 48) &&& 0xfffffffffffff000#64) +
          ((r.pl.symAddr "__libc" + BitVec.ofInt 64 48) &&& 0xfff#64) =
          r.pl.symAddr "__libc" + BitVec.ofNat 64 48
        rw [bv64_page_add_lo12]; rfl)
      (by simp [envGet, htbl6]) ?_
    have hinv2 := hinv1.after_writeLibc (off := 48) (Or.inr rfl) (val := 4096#64)
    wp_erased_steps
    refine wpOps_store_glob8_world hinv2 (oid := 4) (addr := r.pl.symAddr "__progname_full")
      (val := r.argv0Ptr) (by rw [hinv2.hOrigins]; rfl) hok.nw_progFull
      (by
        change (r.pl.symAddr "__progname_full" &&& 0xfffffffffffff000#64) +
          (r.pl.symAddr "__progname_full" &&& 0xfff#64) = r.pl.symAddr "__progname_full"
        exact bv64_page_add_lo12 _)
      (by simp [envGet, BitVec.sub_zero, hnz]) ?_
    have hinv3 := hinv2.after_writeGlob8 (oid := 4) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (val := r.argv0Ptr)
    wp_erased_steps
    simp only [BitVec.sub_zero, hnz, Bool.false_eq_true, ↓reduceIte]
    -- Block 11: store `__progname`, branch to Block 12
    wp_erased_enter
    wp_erased_steps
    refine wpOps_store_glob8_world hinv3 (oid := 5) (addr := r.pl.symAddr "__progname")
      (val := r.argv0Ptr) (by rw [hinv3.hOrigins]; rfl) hok.nw_prog
      (by
        change (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64) +
          (r.pl.symAddr "__progname" &&& 0xfff#64) = r.pl.symAddr "__progname"
        exact bv64_page_add_lo12 _)
      rfl ?_
    have hinv4 := hinv3.after_writeGlob8 (oid := 5) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      (val := r.argv0Ptr)
    wp_erased_steps
    exact hExit 12 _ _ (by simp) ⟨rfl, hinv4, by simp [envCtx, initLibcEnvCtx, arm64V4Arch]⟩
  -- Block 7: load `aux[16]` (`ab 0 + 176`), `aux[32]` (`ab 0 + 304`), store `__hwcap`, branch
  wp_erased_enter
  wp_erased_steps
  refine wpOps_load_aux_world hok hinv (idx := 16) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  wp_erased_steps
  refine wpOps_load_aux_world hok hinv (idx := 32) (by decide)
    (by simp [envGet, Val.as64, hAb0, InitLibcRun.auxBase, BitVec.add_assoc]) ?_
  wp_erased_steps
  refine wpOps_store_glob8_world hinv (oid := 2) (addr := r.pl.symAddr "__hwcap")
    (val := r.tblFinal[16]'(by rw [htbl_len]; decide))
    (by rw [hinv.hOrigins]; rfl) hok.nw_hwcap
    (by
      change (r.pl.symAddr "__hwcap" &&& 0xfffffffffffff000#64) +
        (r.pl.symAddr "__hwcap" &&& 0xfff#64) = r.pl.symAddr "__hwcap"
      exact bv64_page_add_lo12 _)
    rfl ?_
  have hinv' := hinv.after_writeGlob8 (oid := 2) (Or.inr (Or.inl rfl))
    (val := r.tblFinal[16]'(by rw [htbl_len]; decide))
  wp_erased_steps
  by_cases hsys0 : (r.tblFinal[32]'(by rw [htbl_len]; decide) == 0#64) = true
  · rw [ite_eq_left hsys0]; exact hStep10 _ hinv'
  · rw [ite_eq_right hsys0]
    -- Block 8: store `__sysinfo`, branch to Block 10
    wp_erased_enter
    wp_erased_steps
    refine wpOps_store_glob8_world hinv' (oid := 3) (addr := r.pl.symAddr "__sysinfo")
      (val := r.tblFinal[32]'(by rw [htbl_len]; decide))
      (by rw [hinv'.hOrigins]; rfl) hok.nw_sysinfo
      (by
        change (r.pl.symAddr "__sysinfo" &&& 0xfffffffffffff000#64) +
          (r.pl.symAddr "__sysinfo" &&& 0xfff#64) = r.pl.symAddr "__sysinfo"
        exact bv64_page_add_lo12 _)
      rfl ?_
    have hinv'' := hinv'.after_writeGlob8 (oid := 3) (Or.inr (Or.inr (Or.inl rfl)))
      (val := r.tblFinal[32]'(by rw [htbl_len]; decide))
    wp_erased_steps
    exact hStep10 _ hinv''

/-- Region D (Blocks 4–6): `regionLiftTerm_loop` for the `auxv` scan over immutable Origin 6
    (`execveTableWords`) writing into mutable Origin 8 (`aux[0..37]`) via `Pure.scanAuxvPairs`. -/
private theorem initLibc_region_auxv_loop {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hok : InitLibcRunOk r) :
    RegionLiftTerm arm64V4Arch .erased
      (initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes) { tlsBase := 0#64 }
      initLibc_l1 ab (initLibcFinalPost r ab) (initLibcFinalPost r ab) onExit
      r.userState { entry := 4, bodyBlocks := [4, 5, 6], exits := [7] }
      (fun largs w =>
        ∃ (k : Nat) (hk : k < r.pairs.length) (tbl : List (BitVec 64)),
          Pure.scanAuxvPairs (r.pairs.drop k) tbl = r.tblFinal ∧
          InitLibcMemInv r w tbl .postMemset ∧
          largs = [.int .w64 r.argv0Ptr,
            .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1))),
            .int .w64 (r.pairs[k]'hk).1,
            .int .w64 r.auxBase])
      (fun b largs w => b = 7 ∧ largs = [.int .w64 r.argv0Ptr] ∧
        InitLibcMemInv r w r.tblFinal .postMemset) := by
  let envCtx := initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes
  let post := initLibcFinalPost r ab
  let inv : List Val → WorldState InitLibcUser → Prop := fun largs w =>
    ∃ (k : Nat) (hk : k < r.pairs.length) (tbl : List (BitVec 64)),
      Pure.scanAuxvPairs (r.pairs.drop k) tbl = r.tblFinal ∧
      InitLibcMemInv r w tbl .postMemset ∧
      largs = [.int .w64 r.argv0Ptr,
        .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1))),
        .int .w64 (r.pairs[k]'hk).1,
        .int .w64 r.auxBase]
  let meas : List Val → WorldState InitLibcUser → Nat := fun largs _ =>
    match largs with
    | [_, .int .w64 ptr, _, _] => r.pairs.length - (ptr - r.auxvPtr).toNat / 16
    | _ => 0
  refine regionLiftTerm_loop inv meas
    (fun b largs w => b = 7 ∧ largs = [.int .w64 r.argv0Ptr] ∧
      InitLibcMemInv r w r.tblFinal .postMemset)
    fun m largs w F ⟨⟨k, hk, tbl, hscan, hinv, hargs⟩, hm⟩ hExit => ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
  subst hargs
  let e := r.pairs[k]'hk
  let tbl' := Pure.updateAuxSlot tbl e.1 e.2
  have h16k_lt : 16 * (k + 1) < 2 ^ 64 := by
    have htw := ElfInitCore.length_flatMap_bytesLE8 r.tableWords
    have ⟨hidx, _⟩ := execveTableWords_auxv_null r.inputs r.phdrAddr r.phnum r.entryAddr
    have hnw := hok.nw_table
    dsimp only [InitLibcRun.tableBytes, InitLibcRun.tableWords, InitLibcRun.pairs] at htw hnw hk ⊢
    omega
  have hmEq : r.pairs.length - (k + 1) = m := by
    simp only [meas, bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16k_lt,
      show 16 * (k + 1) / 16 = k + 1 by omega] at hm
    exact hm
  -- Shared Block 6 latch continuation after updating `tbl` -> `tbl'`
  have hStep6 : ∀ (w1 : WorldState InitLibcUser),
      InitLibcMemInv r w1 tbl' .postMemset →
      (interpWorld r.userState w1 ∗ F) ⊢
        wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } initLibc_l1 ab post post onExit
          6 [.int .w64 r.argv0Ptr, .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1))),
            .int .w64 r.auxBase] := by
    intro w1 hinv1
    wp_erased_enter
    wp_erased_steps
    by_cases hlast : k + 1 = r.pairs.length
    · -- Last pair: next tag is `AT_NULL = 0#64`
      obtain ⟨hidx, hword⟩ := execveTableWords_auxv_null r.inputs r.phdrAddr r.phnum r.entryAddr
      refine wpOps_load_table_world hok hinv1 hidx
        (by
          change r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1)) = _
          dsimp only [InitLibcRun.auxvPtr, execveAuxvPtr]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          dsimp only [InitLibcRun.pairs] at hlast
          exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
      rw [hword]
      wp_erased_steps
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hFinal : tbl' = r.tblFinal := by
        rw [← hscan, List.drop_eq_getElem_cons hk, Pure.scanAuxvPairs_cons,
          List.drop_eq_nil_of_le (by omega), Pure.scanAuxvPairs_nil]
      rw [hFinal] at hinv1
      exact hExit 7 [.int .w64 r.argv0Ptr] w1 (by simp) (Or.inr ⟨by simp, rfl, rfl, hinv1⟩)
    · -- More pairs remain: next tag `pairs[k+1].1 ≠ 0#64`, loop back to Block 4
      have hk1 : k + 1 < r.pairs.length := by omega
      obtain ⟨hidx, hword⟩ := execveTableWords_auxv_tag r.inputs r.phdrAddr r.phnum r.entryAddr hk1
      refine wpOps_load_table_world hok hinv1 hidx
        (by
          change r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1)) = _
          dsimp only [InitLibcRun.auxvPtr, execveAuxvPtr]
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          dsimp only [InitLibcRun.pairs] at hlast
          exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
      rw [hword]
      wp_erased_steps
      have hnz : (r.pairs[k + 1]'hk1).1 ≠ 0#64 :=
        execveAuxvEntries_tag_ne_zero r.phdrAddr 56 r.phnum r.entryAddr hok.hv.2.1.1 _
          (List.getElem_mem hk1)
      rw [ite_eq_left (bne_iff_ne.mpr hnz)]
      have hptr : r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1)) + 0x10#64 =
          r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1 + 1)) := by
        rw [BitVec.add_assoc, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
          ← BitVec.ofNat_add]
        exact congrArg (r.auxvPtr + BitVec.ofNat 64 ·) (by omega)
      rw [hptr]
      have hscan' : Pure.scanAuxvPairs (r.pairs.drop (k + 1)) tbl' = r.tblFinal := by
        rw [← hscan, List.drop_eq_getElem_cons hk, Pure.scanAuxvPairs_cons]
      have h16k2_lt : 16 * (k + 1 + 1) < 2 ^ 64 := by
        have htw := ElfInitCore.length_flatMap_bytesLE8 r.tableWords
        have ⟨hidx', _⟩ := execveTableWords_auxv_null r.inputs r.phdrAddr r.phnum r.entryAddr
        have hnw := hok.nw_table
        dsimp only [InitLibcRun.tableBytes, InitLibcRun.tableWords, InitLibcRun.pairs] at htw hnw hk1 ⊢
        omega
      refine hExit 4 _ w1 (by simp) (Or.inl ⟨rfl, ⟨k + 1, hk1, tbl', hscan', hinv1, rfl⟩, ?_⟩)
      simp only [meas, bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16k2_lt,
        show 16 * (k + 1 + 1) / 16 = k + 2 by omega]
      omega
  -- Block 4: compare `e.1` against `0x25` (`b.hi 6`)
  wp_erased_enter
  wp_erased_steps
  have hCondEq :
      (decide (0x25#64 ≤ e.1) && !(e.1 - 0x25#64 == 0#64)) = decide (0x25#64 < e.1) := by
    have h25 : (0x25#64 : BitVec 64).toNat = 37 := rfl
    by_cases hgt : 0x25#64 < e.1
    · have hle : 0x25#64 ≤ e.1 := BitVec.le_of_lt hgt
      have hne : e.1 - 0x25#64 ≠ 0#64 := fun h => by
        have ht := congrArg BitVec.toNat h
        rw [BitVec.toNat_sub_of_le hle, BitVec.toNat_zero, h25] at ht
        rw [BitVec.lt_def, h25] at hgt; omega
      simp [hgt, hle, hne]
    · by_cases hle : 0x25#64 ≤ e.1
      · have heq : e.1 = 0x25#64 := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.lt_def, h25] at hgt; rw [BitVec.le_def, h25] at hle; omega
        simp [heq]
      · simp [hgt, hle]
  change _ ⊢ if (decide (0x25#64 ≤ e.1) && !(e.1 - 0x25#64 == 0#64)) = true then _ else _
  rw [hCondEq]
  by_cases hgt : decide (0x25#64 < e.1) = true
  · rw [ite_eq_left hgt]
    have hnot_lt : ¬ e.1.toNat < Pure.auxCnt :=
      mt (Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mpr (BitVec.not_le.mpr (of_decide_eq_true hgt))
    have hupd : tbl' = tbl := by simp [tbl', Pure.updateAuxSlot, hnot_lt]
    rw [← hupd] at hinv
    exact hStep6 w hinv
  · rw [ite_eq_right hgt]
    have hlt : e.1.toNat < Pure.auxCnt :=
      (Pure.ule_0x25_iff_toNat_lt_auxCnt e.1).mp
        (BitVec.not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hgt)))
    have hupd : tbl' = tbl.set e.1.toNat e.2 := by simp [tbl', Pure.updateAuxSlot, hlt]
    -- Block 5: load `e.2` from Origin 6 (`[auxvNext - 8]`), store to Origin 8 (`aux[e.1]`), branch 6
    wp_erased_enter
    wp_erased_steps
    obtain ⟨hidxVal, hwordVal⟩ := execveTableWords_auxv_val r.inputs r.phdrAddr r.phnum r.entryAddr hk
    refine wpOps_load_table_world hok hinv hidxVal
      (by
        change (r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1))) + 0xfffffffffffffff8#64 = _
        dsimp only [InitLibcRun.auxvPtr, execveAuxvPtr]
        rw [BitVec.add_assoc, BitVec.add_assoc]
        have h1 : BitVec.ofNat 64 (16 * (k + 1)) = BitVec.ofNat 64 (16 * k + 8) + 8#64 := by
          rw [← BitVec.ofNat_add]; exact congrArg (BitVec.ofNat 64) (by omega)
        have h2 : (8#64 : BitVec 64) + 0xfffffffffffffff8#64 = 0#64 := by decide
        rw [h1, BitVec.add_assoc, h2, BitVec.add_zero, ← BitVec.ofNat_add]
        exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
    rw [hwordVal]
    wp_erased_steps
    refine wpOps_store_aux_world hok hinv hlt
      (by
        change r.auxBase + (e.1 <<< (3#64 : BitVec 64).toNat) =
          r.auxBase + BitVec.ofNat 64 (8 * e.1.toNat)
        rw [show (3#64 : BitVec 64).toNat = 3 from rfl, bv_shiftLeft3_eq_ofNat_mul8 hlt])
      rfl ?_
    have hinv' := hinv.after_writeAux hlt (val := e.2)
    rw [← hupd] at hinv'
    wp_erased_steps
    exact hStep6 _ hinv'

/-- Region B (Block 1): `regionLiftTerm_loop` for the `envp` null-terminator scan over immutable
    Origin 6 (`execveTableWords`), exiting to Block 2 with `execveAuxvPtr`. -/
private theorem initLibc_region_envp_loop {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hok : InitLibcRunOk r) :
    RegionLiftTerm arm64V4Arch .erased
      (initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes) { tlsBase := 0#64 }
      initLibc_l1 ab (initLibcFinalPost r ab) (initLibcFinalPost r ab) onExit
      r.userState { entry := 1, bodyBlocks := [1], exits := [2] }
      (fun largs w =>
        InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
        ∃ j : Nat, j ≤ r.inputs.envp.length ∧
          largs = [.int .w64 r.argv0Ptr, .int .w64 (r.envpPtr + BitVec.ofNat 64 (8 * j))])
      (fun b largs w => b = 2 ∧ InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
        largs = [.int .w64 r.argv0Ptr, .int .w64 r.auxvPtr]) := by
  let inv : List Val → WorldState InitLibcUser → Prop := fun largs w =>
    InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
    ∃ j : Nat, j ≤ r.inputs.envp.length ∧
      largs = [.int .w64 r.argv0Ptr, .int .w64 (r.envpPtr + BitVec.ofNat 64 (8 * j))]
  let meas : List Val → WorldState InitLibcUser → Nat := fun largs _ =>
    match largs with
    | [_, .int .w64 ptr] => r.inputs.envp.length - (ptr - r.envpPtr).toNat / 8
    | _ => 0
  refine regionLiftTerm_loop inv meas
    (fun b largs w => b = 2 ∧ InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
      largs = [.int .w64 r.argv0Ptr, .int .w64 r.auxvPtr])
    fun m largs w F ⟨⟨hinv, j, hle, hargs⟩, hm⟩ hExit => ?_
  simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
  subst hargs
  have h8j_lt : 8 * j < 2 ^ 64 := by
    have htw := ElfInitCore.length_flatMap_bytesLE8 r.tableWords
    have ⟨hidx, _⟩ := execveTableWords_envp_null r.inputs r.phdrAddr r.phnum r.entryAddr
    have hnw := hok.nw_table
    dsimp only [InitLibcRun.tableBytes, InitLibcRun.tableWords] at htw hnw ⊢
    omega
  have hmEq : r.inputs.envp.length - j = m := by
    simp only [meas, bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8j_lt,
      show 8 * j / 8 = j by omega] at hm
    exact hm
  wp_erased_enter
  wp_erased_steps
  by_cases hj : j = r.inputs.envp.length
  · -- Null terminator at `envp[envc]`: exit to Block 2 with `r.auxvPtr`
    subst hj
    obtain ⟨hidx, hword⟩ := execveTableWords_envp_null r.inputs r.phdrAddr r.phnum r.entryAddr
    refine wpOps_load_table_world hok hinv hidx
      (by
        change r.envpPtr + BitVec.ofNat 64 (8 * r.inputs.envp.length) = _
        dsimp only [InitLibcRun.envpPtr, execveEnvpPtr]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
    rw [hword]
    wp_erased_steps
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hauxv : r.envpPtr + BitVec.ofNat 64 (8 * r.inputs.envp.length) + 8#64 = r.auxvPtr := by
      dsimp only [InitLibcRun.envpPtr, InitLibcRun.auxvPtr, execveEnvpPtr, execveAuxvPtr]
      rw [BitVec.add_assoc, BitVec.add_assoc,
        show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
        ← BitVec.ofNat_add]
      exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)
    rw [hauxv]
    exact hExit 2 _ w (by simp) (Or.inr ⟨by simp, rfl, hinv, rfl⟩)
  · -- Non-null entry `envp[j]`: loop back to Block 1 with `j + 1`
    have hjlt : j < r.inputs.envp.length := by omega
    obtain ⟨hidx, hword⟩ := execveTableWords_envp_getElem r.inputs r.phdrAddr r.phnum r.entryAddr hjlt
    refine wpOps_load_table_world hok hinv hidx
      (by
        change r.envpPtr + BitVec.ofNat 64 (8 * j) = _
        dsimp only [InitLibcRun.envpPtr, execveEnvpPtr]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact congrArg (r.sp0 + BitVec.ofNat 64 ·) (by omega)) ?_
    rw [hword]
    wp_erased_steps
    rw [ite_eq_left (bne_iff_ne.mpr (execveEnvpAddr_ne_zero hok.hv hjlt))]
    have hnext : r.envpPtr + BitVec.ofNat 64 (8 * j) + 8#64 =
        r.envpPtr + BitVec.ofNat 64 (8 * (j + 1)) := by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        ← BitVec.ofNat_add]
      exact congrArg (r.envpPtr + BitVec.ofNat 64 ·) (by omega)
    rw [hnext]
    have h8j1_lt : 8 * (j + 1) < 2 ^ 64 := by
      have htw := ElfInitCore.length_flatMap_bytesLE8 r.tableWords
      have ⟨hidx', _⟩ := execveTableWords_envp_null r.inputs r.phdrAddr r.phnum r.entryAddr
      have hnw := hok.nw_table
      dsimp only [InitLibcRun.tableBytes, InitLibcRun.tableWords] at htw hnw ⊢
      omega
    refine hExit 1 _ w (by simp) (Or.inl ⟨rfl, ⟨hinv, j + 1, by omega, rfl⟩, ?_⟩)
    simp only [meas, bv64_add_sub_cancel_left, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h8j1_lt,
      show 8 * (j + 1) / 8 = j + 1 by omega]
    omega

/-- Full whole-atom `RegionLiftTerm` composing Regions A–G (`0 → 1 → 2..3 → 4..6 → 7..11 → 12..13
    → 14..18`) for `initLibc_l1`. -/
private theorem initLibc_region_full {r : InitLibcRun} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (hok : InitLibcRunOk r) (hAb0 : ab 0 = r.ab0) :
    RegionLiftTerm arm64V4Arch .erased
      (initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes) { tlsBase := 0#64 }
      initLibc_l1 ab (initLibcFinalPost r ab) (initLibcFinalPost r ab) onExit
      r.userState { entry := 0, bodyBlocks := List.range 19, exits := [] }
      (fun largs w => largs = [.int .w64 r.envpPtr, .int .w64 r.argv0Ptr] ∧
        w = ⟨r.initMem, .preMemset⟩)
      (fun _ _ _ => False) := by
  let envCtx := initLibcEnvCtx r.pl r.oldTp r.phdrAddr r.phnum r.phdrBytes
  let post := initLibcFinalPost r ab
  -- Compose Regions F + G (Blocks 12 → 14 → ret)
  have h12 : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } initLibc_l1 ab post post
      onExit r.userState { entry := 12, bodyBlocks := List.range 19, exits := [] }
      (fun largs w => InitLibcMemInv r w r.tblFinal .postMemset ∧
        ∃ idx : Nat, idx ≤ r.s0.length ∧
          largs = [.int .w64 (r.pl.symAddr "__progname" &&& 0xfffffffffffff000#64),
            .int .w64 (r.argv0Ptr + BitVec.ofNat 64 idx)])
      (fun _ _ _ => False) :=
    regionLiftTerm_seq (rv₁ := { entry := 12, bodyBlocks := [11, 12, 13], exits := [14] })
      rfl (initLibc_region_basename_loop (ab := ab) hok) fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact regionLiftTerm_weaken (initLibc_region_tail hok hAb0)
        (fun _ _ ⟨_, h1, h2⟩ => ⟨h1, h2⟩) (fun _ _ _ h => nomatch h)
  -- Compose Regions E + (F..G) (Blocks 7 → 12 → ret)
  have h7 : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } initLibc_l1 ab post post
      onExit r.userState { entry := 7, bodyBlocks := List.range 19, exits := [] }
      (fun largs w => largs = [.int .w64 r.argv0Ptr] ∧ InitLibcMemInv r w r.tblFinal .postMemset)
      (fun _ _ _ => False) :=
    regionLiftTerm_seq (rv₁ := { entry := 7, bodyBlocks := [7, 8, 10, 11], exits := [12] })
      rfl (initLibc_region_hwcap_progname hok hAb0) fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact regionLiftTerm_weaken h12
        (fun _ _ ⟨_, hinv, hargs⟩ => ⟨hinv, 0, Nat.zero_le _, hargs⟩) (fun _ _ _ h => nomatch h)
  -- Compose Regions D + (E..G) (Blocks 4 → 7 → ret)
  have h4 : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } initLibc_l1 ab post post
      onExit r.userState { entry := 4, bodyBlocks := List.range 19, exits := [] }
      (fun largs w => ∃ (k : Nat) (hk : k < r.pairs.length) (tbl : List (BitVec 64)),
        Pure.scanAuxvPairs (r.pairs.drop k) tbl = r.tblFinal ∧
        InitLibcMemInv r w tbl .postMemset ∧
        largs = [.int .w64 r.argv0Ptr,
          .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * (k + 1))),
          .int .w64 (r.pairs[k]'hk).1,
          .int .w64 r.auxBase])
      (fun _ _ _ => False) :=
    regionLiftTerm_seq (rv₁ := { entry := 4, bodyBlocks := [4, 5, 6], exits := [7] })
      rfl (initLibc_region_auxv_loop (ab := ab) hok) fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact regionLiftTerm_weaken h7
        (fun _ _ ⟨_, h1, h2⟩ => ⟨h1, h2⟩) (fun _ _ _ h => nomatch h)
  -- Compose Region C (Blocks 2–3) + (D..G)
  have h2 : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } initLibc_l1 ab post post
      onExit r.userState { entry := 2, bodyBlocks := List.range 19, exits := [] }
      (fun largs w => InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
        largs = [.int .w64 r.argv0Ptr, .int .w64 r.auxvPtr])
      (fun _ _ _ => False) := by
    refine regionLiftTerm_seq
      (rv₁ := { entry := 2, bodyBlocks := [2, 3], exits := [4] })
      (midPost := fun b largs w => b = 4 ∧
        InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
        ∃ h0 : 0 < r.pairs.length,
          largs = [.int .w64 r.argv0Ptr, .int .w64 (r.auxvPtr + BitVec.ofNat 64 (16 * 1)),
            .int .w64 (r.pairs[0]'h0).1, .int .w64 r.auxBase]) rfl ?_ ?_
    · intro largs w F ⟨hinv, hargs⟩ hExit
      subst hargs
      simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
      -- Block 2: store `r.auxvPtr` to `__libc + 8`, load `pairs[0].1`
      wp_erased_enter
      wp_erased_steps
      refine wpOps_store_libc_world hok hinv (off := 8) (val := r.auxvPtr) (by decide)
        (by
          change ((r.pl.symAddr "__libc" + BitVec.ofInt 64 8) &&& 0xfffffffffffff000#64) +
            ((r.pl.symAddr "__libc" + BitVec.ofInt 64 8) &&& 0xfff#64) =
            r.pl.symAddr "__libc" + BitVec.ofNat 64 8
          rw [bv64_page_add_lo12]; rfl)
        rfl ?_
      have hinv1 := hinv.after_writeLibc (off := 8) (Or.inl rfl) (val := r.auxvPtr)
      wp_erased_steps
      have h0 : 0 < r.pairs.length := by simp [InitLibcRun.pairs]; omega
      obtain ⟨hidx0, hword0⟩ := execveTableWords_auxv_tag r.inputs r.phdrAddr r.phnum r.entryAddr h0
      refine wpOps_load_table_world hok hinv1 hidx0
        (by simp [InitLibcRun.auxvPtr, execveAuxvPtr]) ?_
      rw [hword0]
      wp_erased_steps
      have hnz0 : (r.pairs[0]'h0).1 ≠ 0#64 :=
        execveAuxvEntries_tag_ne_zero r.phdrAddr 56 r.phnum r.entryAddr hok.hv.2.1.1 _
          (List.getElem_mem h0)
      rw [ite_eq_right (by simp [beq_eq_false_iff_ne.mpr hnz0])]
      -- Block 3: compute `ab 0 + 48`, branch to Block 4
      wp_erased_enter
      wp_erased_steps
      rw [hAb0]
      exact hExit 4 _ _ (by simp) ⟨rfl, hinv1, h0, rfl⟩
    · intro b hb; simp only [List.mem_singleton] at hb; subst hb
      exact regionLiftTerm_weaken h4
        (fun _ _ ⟨_, hinv, h0, hargs⟩ => ⟨0, h0, Pure.initAuxTable, by simp [InitLibcRun.tblFinal],
          hinv, hargs⟩)
        (fun _ _ _ h => nomatch h)
  -- Compose Region B (Block 1 envp loop) + (C..G)
  have h1 : RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } initLibc_l1 ab post post
      onExit r.userState { entry := 1, bodyBlocks := List.range 19, exits := [] }
      (fun largs w => InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
        ∃ j : Nat, j ≤ r.inputs.envp.length ∧
          largs = [.int .w64 r.argv0Ptr, .int .w64 (r.envpPtr + BitVec.ofNat 64 (8 * j))])
      (fun _ _ _ => False) :=
    regionLiftTerm_seq (rv₁ := { entry := 1, bodyBlocks := [1], exits := [2] })
      rfl (initLibc_region_envp_loop (ab := ab) hok) fun b hb => by
      simp only [List.mem_singleton] at hb; subst hb
      exact regionLiftTerm_weaken h2
        (fun _ _ ⟨_, h1, h2⟩ => ⟨h1, h2⟩) (fun _ _ _ h => nomatch h)
  -- Region A (Block 0: `bl memset(r.auxBase, 0, 304)` + store `__environ`) + (B..G)
  refine regionLiftTerm_seq
    (rv₁ := { entry := 0, bodyBlocks := [0], exits := [1] })
    (midPost := fun b largs w => b = 1 ∧ InitLibcMemInv r w Pure.initAuxTable .postMemset ∧
      largs = [.int .w64 r.argv0Ptr, .int .w64 (r.envpPtr + BitVec.ofNat 64 (8 * 0))]) rfl ?_ ?_
  · intro largs w F ⟨hargs, hw⟩ hExit
    subst hargs; subst hw
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    wp_erased_enter
    wp_erased_steps
    have hCallMemset : envCtx.calls 0 1 initLibcMemsetV4Spec := Or.inl ⟨rfl, rfl, rfl⟩
    let memsetFrame : SepProp :=
      interp (L := AtomSep.IPM.instIpmLogicAtomSep) r.initMem ∗
      ptsToUninit r.ab0 48 ∗
      ptsTo (r.pl.symAddr "__default_stacksize") .full r.stackSzBs ∗
      BssDataAtomInit main_tlsAtom r.pl ∗ BssDataAtomInit builtin_tlsAtom r.pl ∗
      tpidrOwn .full r.oldTp ∗ ptsTo r.phdrAddr .discarded r.phdrBytes ∗
      ExecveStackLayout r.sp0 r.inputs r.phdrAddr 56 r.phnum r.entryAddr ∗ F
    have h304 : (BitVec.zeroExtend 64 304#32).toNat = 304 := by decide
    have h0b : BitVec.truncate 8 (BitVec.zeroExtend 64 (0#32 ||| 0#32)) = 0#8 := by decide
    wp_erased_call hCallMemset with memsetFrame
    · dsimp only [initLibcMemsetV4Spec, memsetFrame, interpWorld, InitLibcRun.userState,
        InitLibcRun.auxBase, ipm_atomsep_sepConj, arm64_logic_sepConj]
      rw [hAb0, h304]
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left (by have := hok.nw_aux; dsimp only [InitLibcRun.auxBase] at this; omega)
          (Entails.refl _)))
      sep_perm
    · intro rets
      dsimp only [initLibcMemsetV4Spec]
      split
      · rename_i hArgsEq
        simp only [List.cons.injEq, Val.int.injEq, heq_eq_eq, true_and, and_true] at hArgsEq
        rcases hArgsEq with ⟨rfl, rfl, rfl⟩
        dsimp only [memsetFrame]
        rw [sepConj_assoc, sepConj_comm (ptsTo _ .full _), sepConj_assoc]
        refine pure_sepConj_elim_left fun _ => ?_
        -- Allocate Origin 8 (`aux[38]`) into `w.mem` via `interp_alloc_eq`!
        let auxOrigin : Origin := ⟨.mut, ⟨r.auxBase, 304⟩⟩
        let w1 : WorldState InitLibcUser :=
          ⟨(r.initMem.alloc auxOrigin (List.replicate 304 0#8)).1, .postMemset⟩
        have hAllocEq := interp_alloc_eq (L := AtomSep.IPM.instIpmLogicAtomSep)
          r.initMem auxOrigin (List.replicate 304 0#8)
        refine Entails.trans (Q := interpWorld r.userState w1 ∗ F) ?_ ?_
        · dsimp only [interpWorld, InitLibcRun.userState, w1, ipm_atomsep_sepConj, arm64_logic_sepConj]
          rw [hAllocEq, hAb0, h304, h0b]
          dsimp only [auxOrigin, InitLibcRun.auxBase, Kind.dq, ipm_atomsep_sepConj, ipm_atomsep_ptsTo]
          sep_perm
        have hinv1 : InitLibcMemInv r w1 Pure.initAuxTable .postMemset := by
          have hws1 : w1.mem.WellSized :=
            wellSized_alloc r.wellSized_initMem (by dsimp only [auxOrigin]; exact List.length_replicate)
          have h16 : AtomSep.Pure.readSlice (List.replicate libcAtom.size 0#8) 0x10 8 =
              leBytes64 0#64 := by decide
          have h40 : AtomSep.Pure.readSlice (List.replicate libcAtom.size 0#8) 0x28 8 =
              leBytes64 0#64 := by decide
          refine ⟨rfl, hws1, rfl, rfl, rfl, initAuxTable_flatMap_leBytes64.symm,
            Pure.initAuxTable_length, h16, h40⟩
        -- Store `r.envpPtr` to `__environ` (Origin 0), branch to Block 1
        wp_erased_steps
        refine wpOps_store_glob8_world hinv1 (oid := 0) (addr := r.pl.symAddr "__environ")
          (val := r.envpPtr) (by rw [hinv1.hOrigins]; rfl) hok.nw_environ
          (by
            change (r.pl.symAddr "__environ" &&& 0xfffffffffffff000#64) +
              (r.pl.symAddr "__environ" &&& 0xfff#64) = r.pl.symAddr "__environ"
            exact bv64_page_add_lo12 _)
          (by simp [envGet]) ?_
        have hinv2 := hinv1.after_writeGlob8 (oid := 0) (Or.inl rfl) (val := r.envpPtr)
        wp_erased_steps
        exact hExit 1 _ _ (by simp) ⟨rfl, hinv2, by simp⟩
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
  · intro b hb; simp only [List.mem_singleton] at hb; subst hb
    exact regionLiftTerm_weaken h1
      (fun _ _ ⟨_, hinv, hargs⟩ => ⟨hinv, 0, Nat.zero_le _, hargs⟩) (fun _ _ _ h => nomatch h)

/-! ## 6. Top-Level Assembly (`init_libc_atom_ok` & `@[fn_spec "__init_libc"]`) -/

private def initLibcV4Spec (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 x0, .int .w64 x1] =>
        ⌜x0 = execveEnvpPtr sp0 inputs ∧ x1 = execveArgvStrBase inputs ∧ phnum < 2 ^ 64 ∧
          phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
          (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
        ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
        ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsInit pl ∗ tpidrOwn .full oldTp
    | _ => ⌜False⌝
  post := fun _ _ =>
    ErrnoOwn ∗ ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
    ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsPost pl

/-- Existentially packaged `WorldState` for `abiCallOk_of_regionLiftTerm_noTpidrWith_args`
    (carrying `s0`, `stackSzBs`, and `ab0` alongside `InitLibcUser`). -/
private abbrev InitLibcState := List (BitVec 8) × BitVec 64 × List (BitVec 8) × InitLibcUser

private def initLibcShallowState (pl : LinkPlacement) (sp0 : BitVec 64) (inputs : ProcessInputs)
    (phdrAddr : BitVec 64) (phnum : Nat) (entryAddr : BitVec 64)
    (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64) :
    ShallowState InitLibcState SepProp where
  interpState := fun (s0, ab0, stackSzBs, u) =>
    ({ pl, sp0, inputs, phdrAddr, phnum, entryAddr, phdrBytes, oldTp, s0, ab0, stackSzBs } :
      InitLibcRun).userState.interpState u

public section

/-- `init_libcAtom` (`__init_libc`) satisfies `initLibcSpec`. -/
theorem init_libc_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslInitLibcPlacement pl) :
    AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcCtx pl)
      (initLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) := by
  let stSpec := initLibcShallowState pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp
  let v4Spec := initLibcV4Spec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp
  let hLower := initLibc_lowerSound onExit pl oldTp phdrAddr phnum phdrBytes hpl
  have hAbi : AbiCallOk onExit (pl.atomAddr init_libcAtom.id) (initLibcCtx pl)
      (V4CallSpec.toAbiSpec initLibc_cc 480 v4Spec) := by
    refine abiCallOk_of_regionLiftTerm_noTpidrWith_args
      (U := InitLibcState) (stSpec := stSpec)
      (rv := { entry := 0, bodyBlocks := List.range 19, exits := [] })
      (pre := fun ab args args' w =>
        args' = args ∧
        let (s0, ab0, stackSzBs, u) := w.user
        let r : InitLibcRun :=
          { pl, sp0, inputs, phdrAddr, phnum, entryAddr, phdrBytes, oldTp, s0, ab0, stackSzBs }
        ab0 = ab 0 ∧ u = .preMemset ∧ w.mem = r.initMem ∧
        args = [.int .w64 r.envpPtr, .int .w64 r.argv0Ptr] ∧ InitLibcRunOk r)
      (exitPost := fun _ _ _ _ _ => False)
      rfl rfl hLower ?_ ?_
    · -- Unpack `initLibcV4Spec.pre ∗ allocaRes` into `∃ₛ w, ⌜pre⌝ ∗ interpWorld stSpec w`
      intro args ab _
      dsimp only [v4Spec, initLibcV4Spec, allocaRes, allocaResAux, initLibc_l1]
      rw [sepConj_emp]
      split
      · rename_i x0 x1
        refine Entails.trans (Q :=
          ⌜x0 = execveEnvpPtr sp0 inputs ∧ x1 = execveArgvStrBase inputs ∧ phnum < 2 ^ 64 ∧
            phdrBytes.length = 56 * phnum ∧ phdrAddr.toNat + 56 * phnum ≤ 2 ^ 64 ∧
            (∀ i < phnum, word32OfBytesLE phdrBytes (56 * i) ≠ 7#32)⌝ ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ initLibcGlobalsInit pl ∗ tpidrOwn .full oldTp ∗
          ptsToUninit (ab 0) 352) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hx0, hx1, hphnum_lt, hphdr_len, hphdr_bound, hno_tls⟩ => ?_
        subst hx0; subst hx1
        have hEx := Entails.of_eq (pers_dup (ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr))
        refine Entails.trans (sepConj_mono_left _ (Entails.trans hEx (sepConj_mono_left _
          (Entails.trans hEx (sepConj_mono_left _
            (Entails.trans hEx (sepConj_mono_left _ ExecveStackLayout.valid_and_sp))))))) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
          (sepConj_mono_left _ (sepConj_mono_right _ ExecveStackLayout.table_ptsTo)))) ?_
        refine Entails.trans (sepConj_mono_left _ (sepConj_mono_left _
          (sepConj_mono_right _ ExecveStackLayout.argv0_cstr_ptsTo))) ?_
        refine Entails.trans (Q :=
          ⌜inputs.Valid ∧ sp0 = execveInitialSp inputs ∧ sp0.toNat % 16 = 0⌝ ∗
          (∃ₛ s0, ⌜inputs.argv.head? = some s0 ∧ 0#8 ∉ s0 ∧ execveArgvStrBase inputs ≠ 0#64⌝ ∗
            ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8])) ∗
          ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
          initLibcGlobalsInit pl ∗ ptsToUninit (ab 0) 352 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun ⟨hv, hsp0, _⟩ => ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun s0 => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun ⟨_, hs0_nn, hargv0_nz⟩ => ?_
        refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_left _ (unpack_initLibcGlobalsInit pl hpl)))) ?_
        refine Entails.trans (Q :=
          (∃ₛ stackSzBs, ⌜stackSzBs.length = default_stacksizeAtom.size⌝ ∗
            ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
            ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
            ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
            ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
            ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
            ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
            ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
            BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl) ∗
          ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
          ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
          ptsToUninit (ab 0) 352 ∗
          ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
          ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp) (by sep_perm) ?_
        rw [sepExists_sepConj_left]; refine sepExists_elim fun stackSzBs => ?_
        rw [sepConj_assoc]; refine pure_sepConj_elim_left fun hstack_len => ?_
        refine Entails.trans (Q :=
          ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
          ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
          ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
          ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
          ptsToUninit (ab 0) 352 ∗
          (ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
           BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
           ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
           ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp)) (by sep_perm) ?_
        refine Entails.trans (sepConj_mono ptsTo_noWrap (sepConj_mono ptsTo_noWrap
          (sepConj_mono ptsTo_noWrap (sepConj_mono ptsTo_noWrap
            (sepConj_mono ptsTo_noWrap (sepConj_mono ptsTo_noWrap
              (sepConj_mono ptsTo_noWrap (sepConj_mono ptsTo_noWrap
                (sepConj_mono_left _ (extract_pers (ptsToUninit_va_bound (by decide)))))))))))) ?_
        refine Entails.trans (Q :=
          ⌜(pl.symAddr "__environ").toNat + (List.replicate environAtom.size 0#8).length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.symAddr "__hwcap").toNat + (List.replicate hwcapAtom.size 0#8).length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.symAddr "__sysinfo").toNat + (List.replicate sysinfoAtom.size 0#8).length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.symAddr "__progname_full").toNat + (List.replicate progname_fullAtom.size 0#8).length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.symAddr "__progname").toNat + (List.replicate prognameAtom.size 0#8).length ≤ 2 ^ 64⌝ ∗
          ⌜(pl.symAddr "__libc").toNat + (List.replicate libcAtom.size 0#8).length ≤ 2 ^ 64⌝ ∗
          ⌜(execveArgvStrBase inputs).toNat + (s0 ++ [0#8]).length ≤ 2 ^ 64⌝ ∗
          ⌜sp0.toNat + ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)).length ≤ 2 ^ 64⌝ ∗
          ⌜(ab 0).toNat + 352 ≤ USER_VA_LIMIT⌝ ∗
          (ptsTo (pl.symAddr "__default_stacksize") .full stackSzBs ∗
           ptsTo (pl.symAddr "__environ") .full (List.replicate environAtom.size 0#8) ∗
           ptsTo (pl.symAddr "__hwcap") .full (List.replicate hwcapAtom.size 0#8) ∗
           ptsTo (pl.symAddr "__sysinfo") .full (List.replicate sysinfoAtom.size 0#8) ∗
           ptsTo (pl.symAddr "__progname_full") .full (List.replicate progname_fullAtom.size 0#8) ∗
           ptsTo (pl.symAddr "__progname") .full (List.replicate prognameAtom.size 0#8) ∗
           ptsTo (pl.symAddr "__libc") .full (List.replicate libcAtom.size 0#8) ∗
           BssDataAtomInit main_tlsAtom pl ∗ BssDataAtomInit builtin_tlsAtom pl ∗
           ptsTo (execveArgvStrBase inputs) .discarded (s0 ++ [0#8]) ∗
           ptsTo sp0 .discarded ((execveTableWords inputs phdrAddr 56 phnum entryAddr).flatMap (Obj.bytesLE 8)) ∗
           ptsToUninit (ab 0) 352 ∗
           ExecveStackLayout sp0 inputs phdrAddr 56 phnum entryAddr ∗
           ptsTo phdrAddr .discarded phdrBytes ∗ tpidrOwn .full oldTp)) (by sep_perm) ?_
        refine pure_sepConj_elim_left fun nw0 => pure_sepConj_elim_left fun nw2 =>
          pure_sepConj_elim_left fun nw3 => pure_sepConj_elim_left fun nw4 =>
          pure_sepConj_elim_left fun nw5 => pure_sepConj_elim_left fun nw1 =>
          pure_sepConj_elim_left fun nw7 => pure_sepConj_elim_left fun nw6 =>
          pure_sepConj_elim_left fun hAbVa => ?_
        simp only [List.length_replicate] at nw0 nw1 nw2 nw3 nw4 nw5
        let r : InitLibcRun :=
          { pl, sp0, inputs, phdrAddr, phnum, entryAddr, phdrBytes, oldTp, s0, ab0 := ab 0, stackSzBs }
        have hok : InitLibcRunOk r :=
          ⟨hv, hsp0, hphnum_lt, hphdr_len, hphdr_bound, hno_tls, hs0_nn, hargv0_nz,
           hstack_len, hpl.builtin_tls_bound, nw0, nw1, nw2, nw3, nw4, nw5, nw6, nw7,
           Nat.le_trans hAbVa (by decide)⟩
        let w0 : WorldState InitLibcState := ⟨r.initMem, (s0, ab 0, stackSzBs, .preMemset)⟩
        refine Entails.trans ?_ (sepExists_intro _ w0)
        refine pure_sepConj_intro_left ⟨rfl, rfl, rfl, rfl, rfl, hok⟩ ?_
        change _ ⊢ interp (L := arm64V4Arch.logic) r.initMem ∗ r.userState.interpState .preMemset
        rw [r.interp_initMem]
        dsimp only [InitLibcRun.userState, r]
        have hSplit : ptsToUninit (ab 0) 352 =
            (ptsToUninit (ab 0) 48 ∗ ptsToUninit (ab 0 + 48#64) 304) :=
          ptsToUninit_split (ab 0) 48 304 (by decide)
        rw [hSplit]
        sep_perm
      · exact Entails.trans (sepConj_elim_left _ _) (pure_elim False.elim)
    · -- Execute `initLibc_region_full` by transporting `WorldState InitLibcState` to `WorldState InitLibcUser`
      intro args ab _ largs w F ⟨hEqArgs, hab0, hu, hmem, hargs, hok⟩ _
      rcases w with ⟨mem, s0, ab0, stackSzBs, u⟩
      dsimp only at hab0 hu hmem hargs hok
      subst hEqArgs; subst hu; subst hmem
      let r : InitLibcRun :=
        { pl, sp0, inputs, phdrAddr, phnum, entryAddr, phdrBytes, oldTp, s0, ab0, stackSzBs }
      exact initLibc_region_full (r := r) (ab := ab) (onExit := fun out _ => onExit out)
        hok hab0.symm largs ⟨r.initMem, .preMemset⟩ F ⟨hargs, rfl⟩ (fun _ _ _ h => nomatch h)
  exact AbiCallOk.conseq (Nat.le_refl 480) (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

@[fn_spec "__init_libc"]
theorem init_libc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (sp0 : BitVec 64) (inputs : ProcessInputs) (phdrAddr : BitVec 64) (phnum : Nat)
    (entryAddr : BitVec 64) (phdrBytes : List (BitVec 8)) (oldTp : BitVec 64)
    (hpl : MuslInitLibcPlacement pl) :
    AbiCallOk onExit (pl.symAddr "__init_libc") (initLibcCtx pl)
      (initLibcSpec pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp) := by
  rw [hpl.init_libc_sym]
  exact init_libc_atom_ok onExit pl sp0 inputs phdrAddr phnum entryAddr phdrBytes oldTp hpl

end

end VerifiedLibraries.Musl
