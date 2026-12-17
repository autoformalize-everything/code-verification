/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.ABI.V2
public import ProofLib.VDec.V2
public import VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed

/-!
# Shared ProofLib V2 Call & IR Helpers (`LibsignalBinary.Proofs.Crypto.V2Helpers`)

Lightweight `ProofLib.VDec.V2` / `ProofLib.ABI.V2` helper definitions and lemmas shared across
symmetric crypto V2 proofs (`Hmac.LibcruxHmac`, `Aes.CbcEnc`, `Aes.CbcDec`).

Intentionally depends ONLY on `ProofLib` and `VerifiedLibraries.RustStd.Proofs.Alloc.RdlAllocZeroed`
(no `Aes`, `Sha2`, or `GeneratedLean` imports) so consumers such as the `s4_arm64_sha256`
comparator slice (`LibcruxHmac`) pull in zero unrelated dependencies.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Crypto.V2Helpers

open Arm64.Process (ProcessOutcome)
open AtomSep (SepProp SepPersistent Dfrac AbiSpec AbiCallOk Entails emp ptsTo ptsToUninit
  ptsTo_append ptsToUninit_add)
open AtomSep.ObjLink (AtomId LinkPlacement)
open AtomSep.ABI.V2 (CallSpec CallSig FnSpecAt fnSpecAt_of_abiCallOk_c fnSpecAt_of_abiCallOk_conseq)
open VDec.IR (AllocaId Val evalSimdThreeSameVal)
open VDec.Lift (FnMachCFG FnHints)
open VDec.V2 (CallCfg)
open VerifiedLibraries.RustStd (rustNoAllocShimSym rustNoAllocShimSpec)

/-- Concrete SysV GPR register lists (`x0`..`x6`) avoiding unreduced `List.finRange` terms. -/
abbrev gprLocs : Nat → List AtomSep.ABI.V2.RegLoc
  | 0 => []
  | 1 => [.x 0]
  | 2 => [.x 0, .x 1]
  | 3 => [.x 0, .x 1, .x 2]
  | 4 => [.x 0, .x 1, .x 2, .x 3]
  | 5 => [.x 0, .x 1, .x 2, .x 3, .x 4]
  | 6 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5]
  | _ => AtomSep.ABI.V2.RegLoc.gprs 7

theorem gprLocs_0 : gprLocs 0 = [] := rfl
theorem gprLocs_1 : gprLocs 1 = [.x 0] := rfl
theorem gprLocs_2 : gprLocs 2 = [.x 0, .x 1] := rfl
theorem gprLocs_3 : gprLocs 3 = [.x 0, .x 1, .x 2] := rfl
theorem gprLocs_4 : gprLocs 4 = [.x 0, .x 1, .x 2, .x 3] := rfl
theorem gprLocs_5 : gprLocs 5 = [.x 0, .x 1, .x 2, .x 3, .x 4] := rfl
theorem gprLocs_6 : gprLocs 6 = [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5] := rfl

/-- SysV C call signature using concrete `gprLocs`. -/
abbrev cSig (nArgs nRets sn : Nat) : CallSig :=
  { argLocs := gprLocs nArgs, retLocs := gprLocs nRets, stackNeed := sn, flavor := .sysv }

/-- Lift a V1 `AbiSpec` to a V2 `CallSpec` using concrete `gprLocs`. -/
abbrev cCallSpec (nArgs nRets sn : Nat) (abi : AbiSpec) : CallSpec where
  sig := cSig nArgs nRets sn
  pre := fun args => abi.pre (CallSig.regsOfVals (gprLocs nArgs) args)
  post := fun args rets => abi.post
    (CallSig.regsOfVals (gprLocs nArgs) args)
    (CallSig.regsOfVals (gprLocs nRets) rets)

/-- Lift a V1 `AbiCallOk` to `FnSpecAt` at an explicit literal symbol name, concrete `gprLocs`,
and reduced `stackNeed`, so `wp_call` matches `FnSpecAt`, discharges `checkCall`, and projects
arguments/returns directly without unreduced `List.finRange` terms. -/
theorem fnSpec_c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {sym : String} (symLit : String)
    (nArgs nRets sn : Nat) {abi : AbiSpec}
    (h : AbiCallOk onExit (pl.symAddr sym) ctx abi)
    (hsym : sym = symLit := by rfl) (hsn : abi.stackNeed = sn := by rfl)
    (hlocs : cSig nArgs nRets sn = CallSig.c nArgs nRets sn .sysv := by rfl)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (gprLocs nArgs)
      ((cSig nArgs nRets sn).readArgs rb)) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' = abi.post
      (CallSig.regsOfVals (gprLocs nArgs) ((cSig nArgs nRets sn).readArgs rb))
      (CallSig.regsOfVals (gprLocs nRets) ((cSig nArgs nRets sn).readRets rb')) := by intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr symLit) (cCallSpec nArgs nRets sn abi) := by
  subst hsym; subst hsn
  have hfn := fnSpecAt_of_abiCallOk_c nArgs nRets h (by rw [← hlocs]; exact hpre) (by rw [← hlocs]; exact hpost)
  have hspec : CallSpec.ofAbiSpec (CallSig.c nArgs nRets abi.stackNeed .sysv) abi =
      cCallSpec nArgs nRets abi.stackNeed abi := by rw [← hlocs]; rfl
  rwa [hspec] at hfn

/-- Atom-addressed variant of `fnSpec_c` matching `pl.atomAddr idLit + 0#64` emitted by `symAddrOfSigs`. -/
theorem fnSpec_atom_c {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {id : AtomId} (idLit : AtomId)
    (nArgs nRets sn : Nat) {abi : AbiSpec}
    (h : AbiCallOk onExit (pl.atomAddr id) ctx abi)
    (hid : id = idLit := by rfl) (hsn : abi.stackNeed = sn := by rfl)
    (hlocs : cSig nArgs nRets sn = CallSig.c nArgs nRets sn .sysv := by rfl)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (gprLocs nArgs)
      ((cSig nArgs nRets sn).readArgs rb)) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' = abi.post
      (CallSig.regsOfVals (gprLocs nArgs) ((cSig nArgs nRets sn).readArgs rb))
      (CallSig.regsOfVals (gprLocs nRets) ((cSig nArgs nRets sn).readRets rb')) := by intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit (pl.atomAddr idLit + BitVec.ofNat 64 0) (cCallSpec nArgs nRets sn abi) := by
  subst hid; subst hsn
  rw [show pl.atomAddr id + BitVec.ofNat 64 0 = pl.atomAddr id from BitVec.add_zero _]
  have hfn := fnSpecAt_of_abiCallOk_c nArgs nRets h (by rw [← hlocs]; exact hpre) (by rw [← hlocs]; exact hpost)
  have hspec : CallSpec.ofAbiSpec (CallSig.c nArgs nRets abi.stackNeed .sysv) abi =
      cCallSpec nArgs nRets abi.stackNeed abi := by rw [← hlocs]; rfl
  rwa [hspec] at hfn

/-- V2 `CallSpec` for the no-op `__rust_no_alloc_shim_is_unstable_v2` symbol. -/
abbrev shimCallSpec : CallSpec :=
  { sig := cSig 0 0 0, pre := fun _ => emp, post := fun _ _ => emp }

/-- Lift `rustNoAllocShimSpec` to `FnSpecAt` for the literal Rust no-alloc shim symbol. -/
theorem shim_fnSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hshim : AbiCallOk onExit (pl.symAddr rustNoAllocShimSym) ctx rustNoAllocShimSpec) :
    ctx ⊢ FnSpecAt onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      shimCallSpec :=
  fnSpecAt_of_abiCallOk_conseq (Nat.le_refl _)
    (fun _ => by dsimp only [shimCallSpec, rustNoAllocShimSpec]; exact Entails.rfl)
    (fun _ _ _ => by dsimp only [shimCallSpec, rustNoAllocShimSpec]; exact Entails.rfl)
    hshim

/-- `eor.16b` (`evalSimdThreeSameVal true true 0#2 3#5`) reduces to 128-bit bitwise XOR. -/
theorem vdec_simdEor16b (vn vm vd : BitVec 128) :
    evalSimdThreeSameVal true true 0#2 3#5 vn vm vd = vn ^^^ vm := by
  dsimp only [evalSimdThreeSameVal]; simp +decide only [↓reduceIte]

/-- Composition rule for splitting straight-line V2 IR op lists under `wpOpsG`. -/
theorem wpOpsG_append {onExit : ProcessOutcome → Prop} {cfg : CallCfg} {ab : AllocaId → BitVec 64}
    (ops1 ops2 : List VDec.IR.Op) (env : List Val) (Q : List Val → SepProp) :
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops1 env
      (fun env' => VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env' Q) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (ops1 ++ ops2) env Q := by
  induction ops1 generalizing env with
  | nil =>
    cases ops2 <;> exact VDec.V2.wpModalG_idem (L := VDec.V2.arm64V2Arch.logic) _
  | cons op rest ih =>
    exact VDec.V2.wpOpG_mono (A := VDec.V2.arm64V2Arch) (fun env' => ih env')

/-- Frame an unused spatial predicate `R` across a straight-line V2 IR op slice. -/
theorem wpOpsG_framed {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {ops : List VDec.IR.Op} {env : List Val}
    {P R : SepProp} {K1 K : List Val → SepProp}
    (h1 : P ⊢ VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops env K1)
    (h2 : ∀ env', (K1 env' ∗ R) ⊢ K env') :
    (P ∗ R) ⊢ VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops env K :=
  Entails.trans (AtomSep.sepConj_mono_left R h1)
    (Entails.trans (VDec.V2.wpOpsG_frame (A := VDec.V2.arm64V2Arch) R)
      (VDec.V2.wpOpsG_mono (A := VDec.V2.arm64V2Arch) h2))

/-- Split a V2 IR op list into `ops1 ++ ops2`, framing `R` out of `ops1` to keep `wp_steps` fast. -/
theorem wpOpsG_split {onExit : ProcessOutcome → Prop} {cfg : CallCfg}
    {ab : AllocaId → BitVec 64} {ops1 ops2 : List VDec.IR.Op} {env0 : List Val}
    {P1 R : SepProp} {K1 K : List Val → SepProp}
    (h1 : P1 ⊢ VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops1 env0 K1)
    (h2 : ∀ env1, (K1 env1 ∗ R) ⊢ VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab ops2 env1 K) :
    (P1 ∗ R) ⊢ VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (ops1 ++ ops2) env0 K :=
  Entails.trans (wpOpsG_framed h1 h2) (wpOpsG_append ops1 ops2 env0 K)

/-- Convenience wrapper for splitting `ptsToUninit addr (a + b)` into `a` and `b` byte ranges. -/
theorem ptsToUninit_split2 (addr : BitVec 64) (a b : Nat) (h : a + b < 2 ^ 64) :
    ptsToUninit addr (a + b) = (ptsToUninit addr a ∗ ptsToUninit (addr + BitVec.ofNat 64 a) b) :=
  ptsToUninit_add (by omega)

/-- Split `ptsToUninit (base + off) (a + b)` into `a` at `off` and `b` at `off + a`. -/
theorem ptsToUninit_split2_add (base : BitVec 64) (off a b : Nat) (h : a + b < 2 ^ 64) :
    ptsToUninit (base + BitVec.ofNat 64 off) (a + b) =
      (ptsToUninit (base + BitVec.ofNat 64 off) a ∗
       ptsToUninit (base + BitVec.ofNat 64 (off + a)) b) := by
  rw [ptsToUninit_split2 _ a b h, AtomSep.atomAddr_add_off_add]

/-- Split `ptsTo addr dq bs` at index `k` into `bs.take k` and `bs.drop k`. -/
theorem ptsTo_take_drop_eq (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    {k : Nat} (hk : k ≤ bs.length) (hlen : bs.length ≤ 2 ^ 64) :
    ptsTo addr dq bs =
      (ptsTo addr dq (bs.take k) ∗ ptsTo (addr + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [ptsTo_append (by simp; omega), List.length_take, Nat.min_eq_left hk]

/-- Any `[off, off + len)` subslice inside a `USER_VA_LIMIT`-bounded frame fits in 64 bits. -/
theorem alloca_off_le_of_va {base : BitVec 64} {frameSz off len : Nat}
    (hva : base.toNat + frameSz ≤ Arm64.USER_VA_LIMIT) (hle : off + len ≤ frameSz) :
    (base + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  have hbnd : base.toNat + frameSz < 2 ^ 64 := Nat.lt_of_le_of_lt hva (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega)]
  omega

/-- A 16-byte-aligned offset within a `USER_VA_LIMIT`-bounded 16B-aligned frame stays 16B-aligned. -/
theorem alloca_add_mod16 {base : BitVec 64} {frameSz off : Nat}
    (hva : base.toNat + frameSz ≤ Arm64.USER_VA_LIMIT) (h16 : base.toNat % 16 = 0)
    (hoff : off ≤ frameSz) (hoff16 : off % 16 = 0) :
    (base + BitVec.ofNat 64 off).toNat % 16 = 0 := by
  have hlt : base.toNat + off < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (by omega : base.toNat + off ≤ Arm64.USER_VA_LIMIT) (by decide)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64),
    Nat.mod_eq_of_lt hlt]
  omega

/-- Contiguous list of `ptsToUninit` chunks starting at `base + off`. -/
abbrev uninitChunks (base : BitVec 64) (off : Nat) : List Nat → SepProp
  | [] => emp
  | [n] => ptsToUninit (base + BitVec.ofNat 64 off) n
  | n :: m :: rest =>
    ptsToUninit (base + BitVec.ofNat 64 off) n ∗ uninitChunks base (off + n) (m :: rest)

theorem ptsToUninit_eq_chunks (base : BitVec 64) (off : Nat) :
    ∀ (sizes : List Nat), sizes ≠ [] → sizes.sum ≤ 2 ^ 64 →
      ptsToUninit (base + BitVec.ofNat 64 off) sizes.sum = uninitChunks base off sizes
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => by simp [uninitChunks]
  | n :: m :: rest, _, hsum => by
    have h1 : n + (m :: rest).sum ≤ 2 ^ 64 := by simpa [List.sum_cons] using hsum
    rw [show (n :: m :: rest).sum = n + (m :: rest).sum from rfl,
      ptsToUninit_add h1, AtomSep.atomAddr_add_off_add,
      ptsToUninit_eq_chunks base (off + n) (m :: rest) (List.cons_ne_nil _ _) (by omega)]

theorem ptsToUninit_zero_eq_chunks (base : BitVec 64) (n m : Nat) (rest : List Nat)
    (hsum : (n :: m :: rest).sum ≤ 2 ^ 64) :
    ptsToUninit base (n :: m :: rest).sum =
      (ptsToUninit base n ∗ uninitChunks base n (m :: rest)) := by
  have h := ptsToUninit_eq_chunks base 0 (n :: m :: rest) (List.cons_ne_nil _ _) hsum
  simpa only [uninitChunks, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero] using h

theorem bv_sub_one_ofNat {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem bv_add_one_ofNat (n : Nat) :
    BitVec.ofNat 64 n + 1#64 = BitVec.ofNat 64 (n + 1) := (BitVec.ofNat_add n 1).symm

theorem bv_ofNat_eq_zero {n : Nat} (hlt : n < 2 ^ 64) (h : BitVec.ofNat 64 n = 0#64) : n = 0 := by
  have := congrArg BitVec.toNat h; simpa [Nat.mod_eq_of_lt hlt] using this

/-- Static `CallCfg` template for `decide`-discharging `checkCall` obligations. -/
@[expose] def staticCallCfgOf (m : FnMachCFG) (hints : FnHints) : CallCfg where
  symAddr := fun _ => 0#64
  symSig? := VDec.V2.symSigOfSigs m.symSigs
  maxCalleeStack := 0
  maxTailStack := 0
  sretSyms := m.sretSyms
  flavor := .sysv
  retCount := hints.retRegs.length
  symSimdSig := VDec.Lift.symSimdSigOf m.symSimdSigs
  vretCount := hints.retVRegs.length

/-- Lift a `decide`-verified `staticCallCfgOf` call-fit check to any concrete `pl` and `mcs`. -/
theorem chk_c_of (pl : LinkPlacement) (m : FnMachCFG) (hints : FnHints)
    (mcs idx nArgs nRets sn : Nat) (hsn : sn ≤ mcs)
    (hfit : VDec.V2.arm64V2Arch.checkCall (staticCallCfgOf m hints) (some idx) nArgs nRets
      (cSig nArgs nRets 0) false (VDec.Lift.symSimdSigOf m.symSimdSigs idx).1 0 = true := by decide) :
    VDec.V2.arm64V2Arch.checkCall (CallCfg.ofFn pl m hints mcs .sysv) (some idx) nArgs nRets
      (cSig nArgs nRets sn) false
      (VDec.V2.arm64V2Arch.symSimdSig (CallCfg.ofFn pl m hints mcs .sysv) idx).1 0 = true := by
  simp only [VDec.V2.CallCfg.checkCall, staticCallCfgOf, CallCfg.ofFn,
    CallSig.fitsCall, Bool.and_eq_true, decide_eq_true_eq] at hfit ⊢
  rcases hfit with ⟨h1, ⟨h2, _⟩, h3⟩
  exact ⟨h1, ⟨h2, decide_eq_true hsn⟩, h3⟩

end LibsignalBinary.Proofs.Crypto.V2Helpers
