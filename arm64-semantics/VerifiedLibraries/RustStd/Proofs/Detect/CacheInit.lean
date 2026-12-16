/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Detect.AtHwcap
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.RustStd.Proofs.CcTable
import VerifiedLibraries.RustStd.Proofs.ShallowHelpers
import VerifiedLibraries.RustStd.Proofs.Detect.CacheInitV4

/-!
# `std_detect::detect::cache::detect_and_initialize` (`VerifiedLibraries.RustStd.Proofs.Detect.CacheInit`)

Verifies the `getauxval` fast path of `std_detect::detect::cache::detect_and_initialize`
(`rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom`, `stackNeed = 304`)
using ProofLib V4 (`CacheInitV4`) whenever `AT_HWCAP ≠ 0 ∨ AT_HWCAP2 ≠ 0`:
- Queries `getauxval(AT_HWCAP = 16)` and `getauxval(AT_HWCAP2 = 26)`,
- Calls `<AtHwcap as From<AuxVec>>::from` into a 78-byte stack `sret` slot,
- Packs the detected AArch64 feature bitset into the 3-word (`24`-byte) global `CACHE`
  (`StdDetectCacheOwn pl`) via its frozen GOT entry, and
- Registers `@[fn_spec "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initialize"]`
  via `#derive_fn_specs`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink VerifiedLibraries.MuslRust

/-! ## `CACHE` Ownership (`StdDetectCacheOwn`) -/

/-- Concrete 24-byte `std_detect::detect::cache::CACHE` ownership (`3 × u64` atomic words). -/
abbrev StdDetectCacheWords (pl : LinkPlacement) (w0 w1 w2 : BitVec 64) : SepProp :=
  ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE") .full
    (Arm64.leBytes64 w0) ∗
  ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" + 8#64) .full
    (Arm64.leBytes64 w1) ∗
  ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" + 16#64) .full
    (Arm64.leBytes64 w2)

/-- Mutable 24-byte `std_detect::detect::cache::CACHE` ownership (any three 64-bit words). -/
@[expose] def StdDetectCacheOwn (pl : LinkPlacement) : SepProp :=
  ∃ₛ (v0 v1 v2 : BitVec 64), StdDetectCacheWords pl v0 v1 v2

/-- Initialized 24-byte `std_detect::detect::cache::CACHE` ownership after `detect_and_initialize`:
    bit 63 (`INITIALIZED = 0x8000_0000_0000_0000`) is set on all three cache words (and word 2
    equals `0x8000_0000_0000_0000`). Individual feature bits in `v0`/`v1` remain abstract (matching
    `AtHwcapOut`). -/
@[expose] def StdDetectCacheInit (pl : LinkPlacement) : SepProp :=
  ∃ₛ (v0 v1 v2 : BitVec 64),
    ⌜v0.getLsbD 63 = true ∧ v1.getLsbD 63 = true ∧ v2 = 0x8000000000000000#64⌝ ∗
    StdDetectCacheWords pl v0 v1 v2

/-- Pack three consecutive 64-bit `CACHE` words into `StdDetectCacheOwn pl`. -/
theorem stdDetectCacheOwn_intro (pl : LinkPlacement) (w0 w1 w2 : BitVec 64) :
    (ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE") .full
        (Arm64.leBytes64 w0) ∗
      ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" + 8#64) .full
        (Arm64.leBytes64 w1) ∗
      ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" + 16#64) .full
        (Arm64.leBytes64 w2)) ⊢
      StdDetectCacheOwn pl := by
  unfold StdDetectCacheOwn
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ w1)
  exact sepExists_intro (fun y => StdDetectCacheWords pl w0 w1 y) w2

/-- Witness that `StdDetectCacheOwn` is inhabited from concrete 24-byte `CACHE` words. -/
theorem StdDetectCacheOwn_init (pl : LinkPlacement) :
    StdDetectCacheWords pl 0#64 0#64 0#64 ⊢ StdDetectCacheOwn pl :=
  stdDetectCacheOwn_intro pl 0#64 0#64 0#64

/-- Pack three initialized `CACHE` words (bit 63 set on all three, word 2 = `0x8000_0000_0000_0000`)
    into `StdDetectCacheInit pl`. -/
theorem stdDetectCacheInit_intro (pl : LinkPlacement) (w0 w1 w2 : BitVec 64)
    (h0 : w0.getLsbD 63 = true) (h1 : w1.getLsbD 63 = true)
    (h2 : w2 = 0x8000000000000000#64) :
    (ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE") .full
        (Arm64.leBytes64 w0) ∗
      ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" + 8#64) .full
        (Arm64.leBytes64 w1) ∗
      ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" + 16#64) .full
        (Arm64.leBytes64 w2)) ⊢
      StdDetectCacheInit pl := by
  unfold StdDetectCacheInit
  have hpure : w0.getLsbD 63 = true ∧ w1.getLsbD 63 = true ∧ w2 = 0x8000000000000000#64 :=
    ⟨h0, h1, h2⟩
  refine Entails.trans (pure_sepConj_intro_left hpure Entails.rfl) ?_
  refine Entails.trans ?_ (sepExists_intro _ w0)
  refine Entails.trans ?_ (sepExists_intro _ w1)
  exact sepExists_intro
    (fun y =>
      ⌜w0.getLsbD 63 = true ∧ w1.getLsbD 63 = true ∧ y = 0x8000000000000000#64⌝ ∗
      StdDetectCacheWords pl w0 w1 y) w2

/-- Forget the initialized-bit postcondition of `StdDetectCacheInit` back to `StdDetectCacheOwn`. -/
theorem stdDetectCacheInit_to_own (pl : LinkPlacement) :
    StdDetectCacheInit pl ⊢ StdDetectCacheOwn pl := by
  unfold StdDetectCacheInit
  refine sepExists_elim fun w0 => sepExists_elim fun w1 => sepExists_elim fun w2 => ?_
  exact Entails.trans (sepConj_elim_right _ _) (stdDetectCacheOwn_intro pl w0 w1 w2)

/-- Split zero-initialized `.bss` ownership of `CACHE` into `StdDetectCacheOwn pl`. -/
theorem bssDataAtomInit_to_stdDetectCacheOwn {pl : LinkPlacement}
    (hsym_cache : pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" =
      pl.atomAddr rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHEAtom.id) :
    BssDataAtomInit rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHEAtom pl ⊢
      StdDetectCacheOwn pl := by
  dsimp only [BssDataAtomInit]
  rw [← hsym_cache]
  change ptsTo (pl.symAddr "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE") .full
    (List.replicate 24 0#8) ⊢ _
  have hrep64 : (List.replicate 24 0#8 : List (BitVec 8)) =
      Arm64.leBytes64 0#64 ++ (Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) := by decide
  rw [hrep64,
    ptsTo_append (bs1 := Arm64.leBytes64 0#64)
      (bs2 := Arm64.leBytes64 0#64 ++ Arm64.leBytes64 0#64) (by simp),
    show BitVec.ofNat 64 (Arm64.leBytes64 0#64).length = 8#64 from rfl,
    ptsTo_append (bs1 := Arm64.leBytes64 0#64) (bs2 := Arm64.leBytes64 0#64) (by simp),
    show BitVec.ofNat 64 (Arm64.leBytes64 0#64).length = 8#64 from rfl,
    BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl]
  exact Entails.trans (by sep_perm) (stdDetectCacheOwn_intro pl 0#64 0#64 0#64)

/-! ## Non-Zero `HWCAP` Helper Lemmas -/

/-- An `AT_HWCAP` value with baseline `HWCAP_FP | HWCAP_ASIMD` (`0x3`) set is non-zero. -/
theorem hwcap_ne_zero_of_fp_asimd {v : BitVec 64} (h : v &&& 0x3#64 = 0x3#64) :
    v ≠ 0#64 := by
  intro hv; rw [hv] at h; exact absurd h (by decide)

/-- Discharge `AT_HWCAP ≠ 0 ∨ AT_HWCAP2 ≠ 0` from baseline `AT_HWCAP &&& 0x3 = 0x3`. -/
theorem hwcap_nz_of_fp_asimd {auxPairs : List (BitVec 64 × BitVec 64)}
    (h : lookupAuxvFirst auxPairs 16#64 &&& 0x3#64 = 0x3#64) :
    lookupAuxvFirst auxPairs 16#64 ≠ 0#64 ∨ lookupAuxvFirst auxPairs 26#64 ≠ 0#64 :=
  Or.inl (hwcap_ne_zero_of_fp_asimd h)

private theorem or_ne_zero_of_disj {a b : BitVec 64} (h : b ≠ 0#64 ∨ a ≠ 0#64) :
    ((a ||| b) == 0#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro hor
  rcases h with hb | ha
  · apply hb; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi0 : (a ||| b).getLsbD i = false := by rw [hor]; simp
    rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hi0; simpa using hi0.2
  · apply ha; apply BitVec.eq_of_getLsbD_eq; intro i _
    have hi0 : (a ||| b).getLsbD i = false := by rw [hor]; simp
    rw [BitVec.getLsbD_or, Bool.or_eq_false_iff] at hi0; simpa using hi0.1

/-! ## AAPCS64 Contract (`detectAndInitSpec`) -/

/-- AAPCS64 contract for `std_detect::detect::cache::detect_and_initialize` on the `getauxval`
    fast path (`stackNeed = 304`), preserving `libc.auxv`, `auxPairs`, `ErrnoOwn`, and updating
    the 24-byte `CACHE` global. -/
@[expose] def detectAndInitSpec (pl : LinkPlacement) (libcAddr auxvPtr : BitVec 64)
    (dqLibc dqAuxv : Dfrac) (auxPairs : List (BitVec 64 × BitVec 64)) : AbiSpec where
  stackNeed := 304
  pre := fun _ =>
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    StdDetectCacheOwn pl
  post := fun _ _ =>
    ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
    ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
    ErrnoOwn ∗
    StdDetectCacheInit pl

#derive_abi_frames detectAndInitSpec

/-! ## Private V4 WP Stepping Helpers -/

private abbrev stdDetectCacheSym : String :=
  "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE"

private abbrev atHwcapFromSym : String :=
  "_RNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4from"

private abbrev detectAndInitAtom : CodeAtom :=
  rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom

private theorem sep_dup {P : SepProp} [SepPersistent P] : P ⊢ P ∗ P := by
  rw [← pers_dup P]; exact Entails.rfl

private def isPureOrAlloca8Load (lo hi : Int) : List ProofLib.V4.Op → Bool
  | [] => true
  | .pure (.allocaAddr 0 off) [] :: .load .w8 0 :: rest =>
      decide (lo ≤ off ∧ off < hi) && isPureOrAlloca8Load lo hi rest
  | .pure _ _ :: rest => isPureOrAlloca8Load lo hi rest
  | _ => false

private theorem wpOps_pureOrAlloca8Loads_erased
    (envCtx : ProofLib.Arm64.V4.Arm64EnvCtx) (cfg : ProofLib.Arm64.V4.Arm64CallCfg)
    (ab : ProofLib.V4.AllocaId → BitVec 64)
    (onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop)
    (bs78 : List (BitVec 8)) (hbs78 : bs78.length = 78)
    (hNw : (ab 0 + 8#64).toNat + 78 ≤ 2 ^ 64)
    (ops : List ProofLib.V4.Op) (env : List ProofLib.V4.Val)
    (k : List ProofLib.V4.Val → SepProp) (P : SepProp)
    (hChk : isPureOrAlloca8Load 8 86 ops = true)
    (hCont : ∀ env' : List ProofLib.V4.Val,
      (ProofLib.V4.Shallow.interp (L := ProofLib.Arm64.V4.arm64V4Arch.logic)
        (memStateSingleMut (ab 0 + 8#64) bs78) ∗ P) ⊢ k env') :
    (ProofLib.V4.Shallow.interp (L := ProofLib.Arm64.V4.arm64V4Arch.logic)
      (memStateSingleMut (ab 0 + 8#64) bs78) ∗ P) ⊢
      ProofLib.V4.wpOps ProofLib.Arm64.V4.arm64V4Arch .erased envCtx cfg ab onExit ops env k := by
  unfold isPureOrAlloca8Load at hChk
  split at hChk
  · exact hCont env
  · rename_i off rest
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hChk
    rcases hChk with ⟨⟨hlo, hhi⟩, hrest⟩
    refine ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := ProofLib.Arm64.V4.arm64V4Arch) rfl ?_
    have hNat : ∃ d : Nat, d < 78 ∧ off = 8 + (d : Int) := by
      refine ⟨(off - 8).toNat, by omega, by omega⟩
    rcases hNat with ⟨d, hd, hoff⟩
    have hAddr : (ProofLib.V4.envGet
        (ProofLib.V4.evalCorePureOp (ProofLib.Arm64.V4.arm64V4Arch.symAddr envCtx) ab
          (ProofLib.Arm64.V4.arm64V4Arch.tlsBase cfg)
          (ProofLib.V4.CorePureOp.allocaAddr 0 off)
          (ProofLib.V4.envGetList env []) :: env) 0).as64 =
        (ab 0 + 8#64) + BitVec.ofNat 64 d := by
      simp only [ProofLib.V4.evalCorePureOp, ProofLib.V4.envGet, List.getD,
        List.getElem?_cons_zero, Option.getD_some, ProofLib.V4.Val.as64]
      rw [hoff, BitVec.add_assoc]
      congr 1
      apply BitVec.eq_of_toNat_eq
      simp
      omega
    refine wpOps_cons_load_shallow_off_erased (oid := 0)
      (o := ⟨.mut, ⟨ab 0 + 8#64, bs78.length⟩⟩) (off := d)
      rfl (show (ab 0 + 8#64).toNat + bs78.length ≤ 2 ^ 64 by omega) (memStateSingleMut_wellSized _ _)
      hAddr (by simp [hbs78, ProofLib.V4.MemW.bytes]; omega) ?_
    exact wpOps_pureOrAlloca8Loads_erased envCtx cfg ab onExit bs78 hbs78 hNw rest _ k P hrest hCont
  · rename_i pop args rest _
    refine ProofLib.V4.Tactics.wpOps_pure_erased_step_val (A := ProofLib.Arm64.V4.arm64V4Arch) rfl ?_
    exact wpOps_pureOrAlloca8Loads_erased envCtx cfg ab onExit bs78 hbs78 hNw rest _ k P hChk hCont
  · cases hChk

private theorem or_bit63_getLsbD (v : BitVec 64) :
    (v ||| 0x8000000000000000#64).getLsbD 63 = true := by
  simp

private theorem bytesLE8_eq_leBytes64 (v : BitVec 64) :
    Arm64.Obj.bytesLE 8 v = Arm64.leBytes64 v :=
  (AtomSep.Pure.leBytes64_eq_bytesLE v).symm

/-! ## Atom-Level & Symbol-Level Verification -/

/-- Atom-level verification of `std_detect::detect::cache::detect_and_initialize` on the
    `getauxval` fast path (`AT_HWCAP ≠ 0 ∨ AT_HWCAP2 ≠ 0`). -/
theorem detect_and_init_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx]
    (libcAddr auxvPtr : BitVec 64) (dqLibc dqAuxv : Dfrac)
    (auxPairs : List (BitVec 64 × BitVec 64))
    (hcode_det : ctx ⊢
      CodeAtomLoaded rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom pl)
    (hgot_cache : ctx ⊢
      GotSlotFrozen pl (.sym "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache5CACHE" false))
    (hcode_hwcap : ctx ⊢
      CodeAtomLoaded
        rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom
        pl)
    (hro_hwcap : ctx ⊢ AtHwcapRoCtx pl)
    (hsym_hwcap :
      pl.symAddr "_RNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4from" =
      pl.atomAddr
        rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom.id)
    (hven_aux1 : pl.veneerAt
      rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id 0x20 = none)
    (hven_aux2 : pl.veneerAt
      rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id 0x2c = none)
    (hven_hwcap : pl.veneerAt
      rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id 0x48 = none)
    (hpairs_nz : ∀ p ∈ auxPairs, p.1 ≠ 0#64)
    (haux_bnd : auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64)
    (hhwcap_nz : lookupAuxvFirst auxPairs 16#64 ≠ 0#64 ∨ lookupAuxvFirst auxPairs 26#64 ≠ 0#64)
    (hgetaux : AbiCallOk onExit (pl.symAddr "getauxval") ctx
      (getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs)) :
    AbiCallOk onExit
      (pl.atomAddr rNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initializeAtom.id)
      ctx
      (detectAndInitSpec pl libcAddr auxvPtr dqLibc dqAuxv auxPairs) := by
  open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges AtomSep.ABI.V2 in
  let gotAddr := pl.gotSlot (.sym stdDetectCacheSym false)
  let cacheAddr := pl.symAddr stdDetectCacheSym
  let getauxvalV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 1 1
    pre := fun args =>
      match args with
      | [Val.int .w64 key] =>
          ⌜key ≠ 23#64 ∧ key ≠ 0#64 ∧
            (∀ p ∈ auxPairs, p.1 ≠ 0#64) ∧ auxvPtr.toNat + (auxPairs.length + 1) * 16 ≤ 2 ^ 64⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn
      | _ => ⌜False⌝
    post := fun args rets =>
      match args, rets with
      | [Val.int .w64 key], [Val.int .w64 ret] =>
          ⌜ret = lookupAuxvFirst auxPairs key⌝ ∗
          ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
          ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
          ErrnoOwn
      | _, _ => ⌜False⌝
  }
  let atHwcapV4 : V4CallSpec SepProp := {
    cc := ccId_sret 2
    pre := fun args =>
      match args with
      | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 outPtr] =>
          ⌜outPtr.toNat + 78 ≤ 2 ^ 64⌝ ∗ ptsToUninit outPtr 78
      | _ => ⌜False⌝
    post := fun args _ =>
      match args with
      | [Val.int .w64 _, Val.int .w64 _, Val.int .w64 outPtr] => AtHwcapOut outPtr
      | _ => ⌜False⌝
  }
  let envCtx : Arm64EnvCtx := {
    symAddr := fun s => if s == 2 then gotAddr else 0#64
    calls := fun sym ccId spec =>
      (sym = 0 ∧ ccId = ccId_gpr 1 1 ∧ spec = getauxvalV4) ∨
      (sym = 1 ∧ ccId = ccId_sret 2 ∧ spec = atHwcapV4)
    callsInd := fun _ _ _ => False
  }
  have hhwcap_ctx : ctx ⊢
      CodeAtomLoaded
        rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom
        pl ∗
      AtHwcapRoCtx pl :=
    Entails.trans sep_dup (sepConj_mono hcode_hwcap hro_hwcap)
  have hLower := cacheInit_lower_l2 (onExit := onExit) pl ctx envCtx
    hcode_det hgot_cache rfl hven_aux1 hven_aux2 hven_hwcap
    (by
      intro spec hcall
      rcases hcall with ⟨_, _, rfl⟩ | ⟨h01, _, _⟩
      · refine ⟨rfl, ?_⟩
        refine fnSpecAt_of_abiCallOk_v4 (cc := cc1_1) (stackNeed := 32) (flavor := .sysv)
          (sig := CallSig.c 1 1 32 .sysv)
          (abiSpec := getauxvalSpec libcAddr auxvPtr dqLibc dqAuxv auxPairs)
          (v4Spec := getauxvalV4) rfl (by dsimp only [getauxvalSpec]; omega)
          (fun rb => by
            simp only [getauxvalV4, getauxvalSpec, readCallConvArgs, cc1_1]
            exact Entails.refl _)
          (fun rb rb' => by
            simp only [getauxvalV4, getauxvalSpec, readCallConvArgs, readCallConvRets, cc1_1]
            exact Entails.refl _)
          hgetaux
      · cases h01)
    (by
      intro spec hcall
      rcases hcall with ⟨h10, _, _⟩ | ⟨_, _, rfl⟩
      · cases h10
      · refine ⟨rfl, ?_⟩
        rw [hsym_hwcap]
        have hAbi : AbiCallOk onExit
            (pl.atomAddr rNvXNtNtNtCs8QWq7jKUpUa_10std_detect6detect2os7aarch64NtB2_7AtHwcapINtNtCs2kXltWtc1W_4core7convert4FromNtNtB4_6auxvec6AuxVecE4fromAtom.id)
            ctx {
              stackNeed := 0
              pre := fun rb => ⌜rb.x8.toNat + 78 ≤ 2 ^ 64⌝ ∗ ptsToUninit rb.x8 78
              post := fun rb _ => AtHwcapOut rb.x8
            } := by
          rw [AbiCallOk.def_iff]
          intro rb cap hsp hcap
          have h1 := (AbiCallOk.def_iff.mp
            (AbiCallOk.mono_ctx hhwcap_ctx (at_hwcap_from_atom_ok onExit pl rb.x8)))
            rb cap hsp hcap
          refine Reaches.mono_pre ?_ h1
          dsimp only [atHwcapFromSpec]
          refine Entails.trans (by sep_perm :
            _ ⊢ ⌜rb.x8.toNat + 78 ≤ 2 ^ 64⌝ ∗
              (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗ ptsToUninit rb.x8 78)) ?_
          refine pure_sepConj_elim_left fun hbnd => ?_
          refine Entails.trans (sepConj_mono (Entails.refl _)
            (pure_sepConj_intro_left (φ := rb.x8 = rb.x8 ∧ rb.x8.toNat + 78 ≤ 2 ^ 64)
              ⟨rfl, hbnd⟩ (Entails.refl _))) ?_
          exact by sep_perm
        refine fnSpecAt_of_abiCallOk_v4 (cc := ccSret2) (stackNeed := 0) (flavor := .sysv)
          (sig := aapcs64SretCallSig 2 0 .sysv) (v4Spec := atHwcapV4)
          rfl (Nat.le_refl 0)
          (fun rb => by
            simp only [atHwcapV4, readCallConvArgs, ccSret2, aapcs64Sret, aapcs64CallConv,
              aapcs64GprLocs, aapcs64VecLocs, mkArm64CallConv]
            exact Entails.refl _)
          (fun rb _ => by
            simp only [atHwcapV4, readCallConvArgs, ccSret2, aapcs64Sret, aapcs64CallConv,
              aapcs64GprLocs, aapcs64VecLocs, mkArm64CallConv]
            exact Entails.refl _)
          hAbi)
  -- Thread persistent `GotSlotFrozen` from `ctx` into the V4 precondition
  let selfV4 : V4CallSpec SepProp := {
    cc := ccId_gpr 0 0
    pre := fun _ =>
      GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      StdDetectCacheOwn pl
    post := fun _ _ =>
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn ∗
      StdDetectCacheInit pl
  }
  have hWithGot : AbiCallOk onExit (pl.atomAddr detectAndInitAtom.id) ctx {
      stackNeed := 304
      pre := fun _ => selfV4.pre []
      post := fun _ _ => selfV4.post [] []
    } := by
    refine abiCallOk_of_v4_noTpidr
      (envCtx := envCtx) (cc := cc0_0) (stackNeed := 304) (flavor := .sysv)
      (fn := cacheInit_l2) (v4Spec := selfV4)
      (Nat.le_refl 304)
      (fun _ => Entails.refl _)
      (fun _ _ => Entails.refl _)
      hLower ?_
    intro args ab
    dsimp only [wpFnTerm, selfV4]
    have halloc : allocaRes cacheInit_l2.allocas ab =
        (⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp) := by
      simp only [cacheInit_l2, allocaRes_singleton]
    have hentry : cacheInit_l2.entry = 0 := rfl
    rw [halloc, hentry]
    let R_aux : SepProp :=
      ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
      ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
      ErrnoOwn
    let postFn : List Val → SepProp := fun _ =>
      |==> ((⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗ ptsToUninit (ab 0) 192 ∗ emp) ∗
        (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
         ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗
         ErrnoOwn ∗
         StdDetectCacheInit pl))
    refine Entails.trans (by dsimp only [R_aux]; sep_perm :
      _ ⊢ ⌜(ab 0).toNat + 192 ≤ 2 ^ 64⌝ ∗
        (GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
         R_aux ∗ StdDetectCacheOwn pl ∗ ptsToUninit (ab 0) 192)) ?_
    refine pure_sepConj_elim_left fun hab_bnd => ?_
    -- Block 0: call `getauxval(16)`, call `getauxval(26)`, rule out dead block 3
    wp_erased_enter
    wp_erased_pure
    refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
      (spec := getauxvalV4)
      (F := GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
        StdDetectCacheOwn pl ∗ ptsToUninit (ab 0) 192)
      (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
    · dsimp only [getauxvalV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
        Option.getD_some, List.map, arm64V4Arch_logic_sepConj]
      change _ ⊢ _
      refine Entails.trans (by dsimp only [R_aux]; sep_perm :
        _ ⊢ (ptsToU64 (libcAddr + 8#64) dqLibc auxvPtr ∗
             ptsTo auxvPtr dqAuxv (encodeAuxvPairs auxPairs) ∗ ErrnoOwn) ∗
            (GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
             StdDetectCacheOwn pl ∗ ptsToUninit (ab 0) 192)) ?_
      exact sepConj_mono
        (pure_sepConj_intro_left ⟨by decide, by decide, hpairs_nz, haux_bnd⟩ (Entails.refl _))
        (Entails.refl _)
    · intro rets1
      rw [arm64V4Arch_logic_sepConj]
      dsimp only [getauxvalV4, envGetList, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, List.map]
      split
      · rename_i hw1 hkey1
        cases hkey1
        refine Entails.trans (by dsimp only [R_aux]; sep_perm :
          _ ⊢ ⌜hw1 = lookupAuxvFirst auxPairs 16#64⌝ ∗
            (R_aux ∗
             GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
             StdDetectCacheOwn pl ∗ ptsToUninit (ab 0) 192)) ?_
        refine pure_sepConj_elim_left fun hhw1 => ?_
        subst hhw1
        wp_erased_pure
        refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
          (spec := getauxvalV4)
          (F := GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
            StdDetectCacheOwn pl ∗ ptsToUninit (ab 0) 192)
          (Or.inl ⟨rfl, rfl, rfl⟩) ?_ ?_
        · dsimp only [getauxvalV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
            Option.getD_some, List.map, arm64V4Arch_logic_sepConj]
          change _ ⊢ _
          exact sepConj_mono
            (pure_sepConj_intro_left ⟨by decide, by decide, hpairs_nz, haux_bnd⟩ (by dsimp only [R_aux]; exact Entails.refl _))
            (Entails.refl _)
        · intro rets2
          rw [arm64V4Arch_logic_sepConj]
          dsimp only [getauxvalV4, envGetList, envGet, List.getD, List.getElem?_cons_zero, Option.getD_some, List.map]
          split
          · rename_i hw2 hkey2
            cases hkey2
            refine Entails.trans (by dsimp only [R_aux]; sep_perm :
              _ ⊢ ⌜hw2 = lookupAuxvFirst auxPairs 26#64⌝ ∗
                (GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
                 R_aux ∗ StdDetectCacheOwn pl ∗ ptsToUninit (ab 0) 192)) ?_
            refine pure_sepConj_elim_left fun hhw2 => ?_
            subst hhw2
            wp_erased_pure
            wp_erased_term
            simp only [BitVec.zero_or, or_ne_zero_of_disj hhwcap_nz, Bool.false_eq_true, ↓reduceIte]
            -- Block 1: call `AtHwcap::from` into `ab 0 + 8#64`, then step blocks 1..14
            wp_erased_enter
            wp_erased_pure
            have hsplit192 : ptsToUninit (ab 0) 192 ⊢
                ptsToUninit (ab 0 + 8#64) 78 ∗
                ptsToUninit (ab 0) 8 ∗
                ptsToUninit (ab 0 + 86#64) 106 := by
              have h1 : ptsToUninit (ab 0) 192 = ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 184 :=
                ptsToUninit_split (ab 0) 8 184 (by omega)
              have h2 : ptsToUninit (ab 0 + 8#64) 184 =
                  ptsToUninit (ab 0 + 8#64) 78 ∗ ptsToUninit (ab 0 + 86#64) 106 := by
                simpa [BitVec.add_assoc] using ptsToUninit_split (ab 0 + 8#64) 78 106 (by omega)
              rw [h1, h2]; exact by sep_perm
            have hout_bnd : (ab 0 + 8#64).toNat + 78 ≤ 2 ^ 64 := by
              rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega)]
              omega
            refine Entails.trans (by sep_perm :
              _ ⊢ ptsToUninit (ab 0) 192 ∗
                (GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗ R_aux ∗ StdDetectCacheOwn pl)) ?_
            refine Entails.trans (sepConj_mono hsplit192 (Entails.refl _)) ?_
            refine wpOps_call_erased_rule arm64V4Arch envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out)
              (spec := atHwcapV4)
              (F := ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗
                GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗ R_aux ∗ StdDetectCacheOwn pl)
              (Or.inr ⟨rfl, rfl, rfl⟩) ?_ ?_
            · simp only [atHwcapV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map, arm64V4Arch_logic_sepConj]
              change _ ⊢ _
              refine Entails.trans (by sep_perm :
                _ ⊢ ptsToUninit (ab 0 + 8#64) 78 ∗
                  (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗
                   GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗ R_aux ∗ StdDetectCacheOwn pl)) ?_
              exact sepConj_mono (pure_sepConj_intro_left hout_bnd (Entails.refl _)) (Entails.refl _)
            · intro retsHw
              rw [arm64V4Arch_logic_sepConj]
              simp only [atHwcapV4, envGetList, envGet, List.getD, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some, List.map, AtHwcapOut]
              refine Entails.trans (by sep_perm :
                _ ⊢ (∃ₛ bs78 : List (BitVec 8), ⌜bs78.length = 78⌝ ∗ ptsTo (ab 0 + 8#64) .full bs78) ∗
                  (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗
                   GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗ R_aux ∗ StdDetectCacheOwn pl)) ?_
              rw [sepExists_sepConj_left]
              refine sepExists_elim fun bs78 => ?_
              refine Entails.trans (by sep_perm :
                _ ⊢ ⌜bs78.length = 78⌝ ∗
                  (ptsTo (ab 0 + 8#64) .full bs78 ∗
                   ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗
                   GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗ R_aux ∗ StdDetectCacheOwn pl)) ?_
              refine pure_sepConj_elim_left fun hbs78 => ?_
              let Frame : SepProp :=
                ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗
                GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗ R_aux ∗ StdDetectCacheOwn pl
              have hLift78 : (ptsTo (ab 0 + 8#64) .full bs78 ∗ Frame) ⊢
                  (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut (ab 0 + 8#64) bs78) ∗ Frame) := by
                rw [memStateSingleMut_interp_eq]; exact Entails.refl _
              refine Entails.trans hLift78 ?_
              -- Bottom-up block proofs: 14 → 13 → 11/12 → 10 → 8/9 → 7 → 6 → 5 → 2/4 → 1 tail
              have hBlk14 : ∀ b14args : List Val,
                  (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut (ab 0 + 8#64) bs78) ∗ Frame) ⊢
                    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cacheInit_l2 ab
                      postFn postFn (fun out _ => onExit out) 14 b14args := by
                intro b14args
                rw [memStateSingleMut_interp_eq]
                wp_erased_enter
                dsimp only [Frame, StdDetectCacheOwn, StdDetectCacheWords]
                refine Entails.trans (by sep_perm :
                  _ ⊢ (∃ₛ v0 v1 v2 : BitVec 64,
                        ptsTo cacheAddr .full (leBytes64 v0) ∗
                        ptsTo (cacheAddr + 8#64) .full (leBytes64 v1) ∗
                        ptsTo (cacheAddr + 16#64) .full (leBytes64 v2)) ∗
                      (GotSlotFrozen pl (.sym stdDetectCacheSym false) ∗
                       ptsTo (ab 0 + 8#64) .full bs78 ∗
                       ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗ R_aux)) ?_
                rw [sepExists_sepConj_left]
                refine sepExists_elim fun v0 => ?_
                rw [sepExists_sepConj_left]
                refine sepExists_elim fun v1 => ?_
                rw [sepExists_sepConj_left]
                refine sepExists_elim fun v2 => ?_
                wp_erased_pure
                have hpageGot : (gotAddr &&& 0xfffffffffffff000#64) + (gotAddr &&& 0x0000000000000fff#64) =
                    gotAddr := by
                  simpa [Obj.pageOf, Obj.lo12Of] using AtomSep.Pure.pageOf_add_lo12Of gotAddr
                refine Entails.trans (by dsimp only [GotSlotFrozen]; rw [bytesLE8_eq_leBytes64]; sep_perm :
                  _ ⊢ ptsTo gotAddr .discarded (leBytes64 cacheAddr) ∗
                    (ptsTo cacheAddr .full (leBytes64 v0) ∗
                     ptsTo (cacheAddr + 8#64) .full (leBytes64 v1) ∗
                     ptsTo (cacheAddr + 16#64) .full (leBytes64 v2) ∗
                     ptsTo (ab 0 + 8#64) .full bs78 ∗
                     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗ R_aux)) ?_
                refine wpOps_load_ptsTo_erased (A := arm64V4Arch) (a := gotAddr)
                  (by simp [envGet, envCtx, arm64V4Arch, hpageGot]) (by simp) ?_
                rw [val_decodeLE_w64]
                wp_erased_pure
                wp_erased_store
                wp_erased_pure
                wp_erased_store
                wp_erased_pure
                wp_erased_store
                wp_erased_term
                dsimp only [postFn]
                have hCacheInit : ∀ a b : BitVec 64,
                    (ptsTo cacheAddr .full (leBytes64 (a ||| 0x8000000000000000#64)) ∗
                     ptsTo (cacheAddr + 8#64) .full (leBytes64 (b ||| 0x8000000000000000#64)) ∗
                     ptsTo (cacheAddr + 16#64) .full (leBytes64 0x8000000000000000#64)) ⊢
                    StdDetectCacheInit pl := fun a b =>
                  stdDetectCacheInit_intro pl _ _ _ (or_bit63_getLsbD a) (or_bit63_getLsbD b) rfl
                have hMerge192 :
                    (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full bs78 ∗ ptsToUninit (ab 0 + 86#64) 106) ⊢
                    |==> ptsToUninit (ab 0) 192 := by
                  have hu : ptsTo (ab 0 + 8#64) .full bs78 ⊢ |==> ptsToUninit (ab 0 + 8#64) 78 := by
                    simpa [hbs78] using ptsTo_uninit_of_full (ab 0 + 8#64) bs78
                  refine Entails.trans (sepConj_mono (bupd_intro _) (sepConj_mono hu (bupd_intro _))) ?_
                  refine Entails.trans (sepConj_mono (Entails.refl _) (bupd_sepConj _ _)) ?_
                  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
                  have hc1 : (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 78) ⊢
                      ptsToUninit (ab 0) 86 := ptsToUninit_coalesce_entails rfl
                  have hc2 : (ptsToUninit (ab 0) 86 ∗ ptsToUninit (ab 0 + 86#64) 106) ⊢
                      ptsToUninit (ab 0) 192 := ptsToUninit_coalesce_entails rfl
                  refine Entails.trans (by sep_perm :
                    _ ⊢ (ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 8#64) 78) ∗ ptsToUninit (ab 0 + 86#64) 106) ?_
                  exact Entails.trans (sepConj_mono hc1 (Entails.refl _)) hc2
                have hPost14 : ∀ (a b : BitVec 64),
                    (ptsTo (cacheAddr + 16#64) .full (leBytes64 0x8000000000000000#64) ∗
                     ptsTo (cacheAddr + 8#64) .full (leBytes64 (b ||| 0x8000000000000000#64)) ∗
                     ptsTo cacheAddr .full (leBytes64 (a ||| 0x8000000000000000#64)) ∗
                     ptsTo gotAddr .discarded (leBytes64 cacheAddr) ∗
                     ptsTo (ab 0 + 8#64) .full bs78 ∗
                     ptsToUninit (ab 0) 8 ∗ ptsToUninit (ab 0 + 86#64) 106 ∗ R_aux) ⊢ postFn [] := by
                  intro a b
                  dsimp only [postFn]
                  refine Entails.trans (by sep_perm :
                    _ ⊢ (ptsToUninit (ab 0) 8 ∗ ptsTo (ab 0 + 8#64) .full bs78 ∗ ptsToUninit (ab 0 + 86#64) 106) ∗
                      ((ptsTo cacheAddr .full (leBytes64 (a ||| 0x8000000000000000#64)) ∗
                        ptsTo (cacheAddr + 8#64) .full (leBytes64 (b ||| 0x8000000000000000#64)) ∗
                        ptsTo (cacheAddr + 16#64) .full (leBytes64 0x8000000000000000#64)) ∗
                       R_aux ∗ ptsTo gotAddr .discarded (leBytes64 cacheAddr))) ?_
                  refine Entails.trans (sepConj_mono hMerge192
                    (Entails.trans (sepConj_mono (hCacheInit a b) (sepConj_mono (Entails.refl _) (affine_elim _)))
                      (bupd_intro _))) ?_
                  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
                  refine Entails.trans (sepConj_mono (pure_sepConj_intro_left hab_bnd (Entails.refl _)) (Entails.refl _)) ?_
                  dsimp only [R_aux]
                  exact by sep_perm
                exact hPost14 _ _
              have hBlk13 : ∀ b13args : List Val,
                  (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut (ab 0 + 8#64) bs78) ∗ Frame) ⊢
                    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cacheInit_l2 ab
                      postFn postFn (fun out _ => onExit out) 13 b13args := by
                intro b13args
                wp_erased_enter
                refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                refine wpTerm_br_erased (A := arm64V4Arch) ?_
                exact hBlk14 _
              have hBlk10 : ∀ b10args : List Val,
                  (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut (ab 0 + 8#64) bs78) ∗ Frame) ⊢
                    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cacheInit_l2 ab
                      postFn postFn (fun out _ => onExit out) 10 b10args := by
                intro b10args
                wp_erased_enter
                refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
                split
                · wp_erased_enter
                  refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                  refine wpTerm_br_erased (A := arm64V4Arch) ?_
                  exact hBlk13 _
                · wp_erased_enter
                  refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                  refine wpTerm_br_erased (A := arm64V4Arch) ?_
                  exact hBlk13 _
              have hBlk9 : ∀ b9args : List Val,
                  (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut (ab 0 + 8#64) bs78) ∗ Frame) ⊢
                    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cacheInit_l2 ab
                      postFn postFn (fun out _ => onExit out) 9 b9args := by
                intro b9args
                wp_erased_enter
                refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                refine wpTerm_br_erased (A := arm64V4Arch) ?_
                exact hBlk10 _
              have hBlk5 : ∀ b5args : List Val,
                  (Shallow.interp (L := arm64V4Arch.logic) (memStateSingleMut (ab 0 + 8#64) bs78) ∗ Frame) ⊢
                    wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } cacheInit_l2 ab
                      postFn postFn (fun out _ => onExit out) 5 b5args := by
                intro b5args
                wp_erased_enter
                refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
                split
                · exact hBlk9 _
                · wp_erased_enter
                  refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                  refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
                  split
                  · exact hBlk9 _
                  · wp_erased_enter
                    refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                    refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
                    split
                    · exact hBlk9 _
                    · wp_erased_enter
                      refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                      refine wpTerm_br_erased (A := arm64V4Arch) ?_
                      exact hBlk10 _
              -- Finish Block 1 tail (48 ops) → branch to Block 4 or Block 2 → Block 5
              refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ Frame (by decide +kernel) fun _ => ?_
              refine wpTerm_condBr_erased (A := arm64V4Arch) ?_
              split
              · wp_erased_enter
                refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                refine wpTerm_br_erased (A := arm64V4Arch) ?_
                exact hBlk5 _
              · wp_erased_enter
                refine wpOps_pureOrAlloca8Loads_erased _ _ _ _ bs78 hbs78 hout_bnd _ _ _ _ (by decide +kernel) fun _ => ?_
                refine wpTerm_br_erased (A := arm64V4Arch) ?_
                exact hBlk5 _
          · refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
            exact pure_sepConj_elim_left fun h => False.elim h
      · refine Entails.trans (by sep_perm : _ ⊢ ⌜False⌝ ∗ _) ?_
        exact pure_sepConj_elim_left fun h => False.elim h
  -- Eliminate `GotSlotFrozen` from `pre` using persistent `hgot_cache : ctx ⊢ GotSlotFrozen ...`
  rw [AbiCallOk.def_iff] at hWithGot ⊢
  intro rb cap hsp hcap
  refine Reaches.mono_pre ?_ (hWithGot rb cap hsp hcap)
  dsimp only [detectAndInitSpec, selfV4]
  have hcGot : ctx ⊢ ctx ∗ GotSlotFrozen pl (.sym stdDetectCacheSym false) :=
    Entails.trans sep_dup (sepConj_mono (Entails.refl _) hgot_cache)
  refine Entails.trans (sepConj_mono hcGot (Entails.refl _)) ?_
  exact by sep_perm

#derive_fn_specs sym "_RNvNtNtCs8QWq7jKUpUa_10std_detect6detect5cache21detect_and_initialize"
  from detect_and_init_atom_ok as detect_and_init_sym_ok

end VerifiedLibraries.RustStd

end
