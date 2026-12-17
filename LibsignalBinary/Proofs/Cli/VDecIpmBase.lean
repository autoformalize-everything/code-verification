/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib
public import ProofLib.IPM
public import ProofLib.VDec.V2

/-!
# Shared VDec V2 + IPM Lemmas & Pair Macros (`LibsignalBinary.Proofs.Cli.VDecIpmBase`)

Reusable V1-to-V2 `AbiCallOk` bridges, address-offset normalization, uninitialized memory
split/merge/reclaim lemmas, hypothesis hiding (`hide_hyp`), and V2 load/store-pair wrappers
and macros shared across `LibsignalBinary/Proofs/Cli/`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Cli.VDecIpmBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU16 ptsToU32 ptsToU64 ptsToU128 ptsToUninit
  ptsTo_append pure_sepConj_intro_left sepExists_intro
)
open AtomSep.ABI.V2 (
  CallSig CallSpec FnSpecAt RegLoc fnSpecAt_of_abiCallOk_conseq
)
open AtomSep.IPM (
  ptsToUninit_merge ptsToUninit_slice0 ptsTo_reclaim_len
)
open VDec.IR (AllocaId)

/-! ## 1. Shared V1 → V2 `FnSpecAt` Bridge & Pair-Op Wrappers -/

abbrev cLocs : Nat → List RegLoc
  | 0 => []
  | 1 => [.x 0]
  | 2 => [.x 0, .x 1]
  | 3 => [.x 0, .x 1, .x 2]
  | 4 => [.x 0, .x 1, .x 2, .x 3]
  | 5 => [.x 0, .x 1, .x 2, .x 3, .x 4]
  | 6 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5]
  | 7 => [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5, .x 6]
  | n => RegLoc.gprs n

abbrev v1Sig (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

abbrev v1SigSret (nArgs nRets stackNeed : Nat) : CallSig where
  argLocs   := .sret :: cLocs nArgs
  retLocs   := cLocs nRets
  stackNeed := stackNeed
  flavor    := .sysv

@[expose] def v1CallSpec (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1Sig nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (cLocs nArgs) args)
  post := fun args rets =>
    abi.post (CallSig.regsOfVals (cLocs nArgs) args)
      (CallSig.regsOfVals (cLocs nRets) rets)

@[expose] def v1CallSpecSret (nArgs nRets maxStack : Nat) (abi : AbiSpec) : CallSpec where
  sig  := v1SigSret nArgs nRets maxStack
  pre  := fun args => abi.pre (CallSig.regsOfVals (.sret :: cLocs nArgs) args)
  post := fun args rets =>
    abi.post (CallSig.regsOfVals (.sret :: cLocs nArgs) args)
      (CallSig.regsOfVals (cLocs nRets) rets)

theorem fnSpecAt_v1 {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (nArgs nRets maxStack : Nat) {abi : AbiSpec}
    (hstack : abi.stackNeed ≤ maxStack)
    (hok : AbiCallOk onExit entry ctx abi)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs nArgs)
        ((cLocs nArgs).map (RegLoc.read rb))) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (cLocs nArgs) ((cLocs nArgs).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs nRets) ((cLocs nRets).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit entry (v1CallSpec nArgs nRets maxStack abi) :=
  fnSpecAt_of_abiCallOk_conseq hstack
    (fun rb => Entails.of_eq (hpre rb))
    (fun rb rb' _ => Entails.of_eq (hpost rb rb')) hok

theorem fnSpecAt_v1Sret {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} [SepPersistent ctx]
    (nArgs nRets maxStack : Nat) {abi : AbiSpec}
    (hstack : abi.stackNeed ≤ maxStack)
    (hok : AbiCallOk onExit entry ctx abi)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (.sret :: cLocs nArgs)
        ((.sret :: cLocs nArgs).map (RegLoc.read rb))) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (.sret :: cLocs nArgs)
            ((.sret :: cLocs nArgs).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs nRets) ((cLocs nRets).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    ctx ⊢ FnSpecAt onExit entry (v1CallSpecSret nArgs nRets maxStack abi) :=
  fnSpecAt_of_abiCallOk_conseq hstack
    (fun rb => Entails.of_eq (hpre rb))
    (fun rb rb' _ => Entails.of_eq (hpost rb rb')) hok

theorem v2_loadPairQ {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (dq : Dfrac) (p1 p2 : BitVec 64) {bs1 bs2 : List (BitVec 8)}
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64)
    (h1 : bs1.length = 16) (h2 : bs2.length = 16) :
    (ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2 ∗
      ((ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest
          (.v128 (word128OfBytesLE bs2 0) ::
            .v128 (word128OfBytesLE bs1 0) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      (.loadPairQ addrIdx :: rest) env K := by
  subst hp1; subst hp2
  exact VDec.V2.wpOpsG_loadPairQ (A := VDec.V2.arm64V2Arch) h1 h2

theorem v2_loadPair64 {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx : Nat} {rest : List VDec.IR.Op}
    {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (dq : Dfrac) (p1 p2 : BitVec 64) {bs1 bs2 : List (BitVec 8)}
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64)
    (h1 : bs1.length = 8) (h2 : bs2.length = 8) :
    (ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2 ∗
      ((ptsTo p1 dq bs1 ∗ ptsTo p2 dq bs2) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest
          (.i64 (word64OfBytesLE bs2 0) ::
            .i64 (word64OfBytesLE bs1 0) :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      (.loadPair64 addrIdx :: rest) env K := by
  subst hp1; subst hp2
  exact VDec.V2.wpOpsG_loadPair64 (A := VDec.V2.arm64V2Arch) h1 h2

theorem v2_storePairQ_uninit {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64) :
    (ptsToUninit p1 32 ∗
      ((ptsTo p1 .full (leBytes128 (VDec.IR.envGet env val1Idx).as128) ∗
        ptsTo p2 .full (leBytes128 (VDec.IR.envGet env val2Idx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2
  exact VDec.V2.wpOpsG_storePairQ_uninit (A := VDec.V2.arm64V2Arch)

theorem v2_storePairQ_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 16#64) :
    (ptsToUninit p1 16 ∗ ptsToUninit p2 16 ∗
      ((ptsTo p1 .full (leBytes128 (VDec.IR.envGet env val1Idx).as128) ∗
        ptsTo p2 .full (leBytes128 (VDec.IR.envGet env val2Idx).as128)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      (.storePairQ addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2
  exact VDec.V2.wpOpsG_storePairQ_split_uninit (A := VDec.V2.arm64V2Arch)

theorem v2_storePair64_uninit {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64) :
    (ptsToUninit p1 16 ∗
      ((ptsTo p1 .full (leBytes64 (VDec.IR.envGet env val1Idx).as64) ∗
        ptsTo p2 .full (leBytes64 (VDec.IR.envGet env val2Idx).as64)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2
  exact VDec.V2.wpOpsG_storePair64_uninit (A := VDec.V2.arm64V2Arch)

theorem v2_storePair64_split {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
    {ab : AllocaId → BitVec 64} {addrIdx val1Idx val2Idx : Nat}
    {rest : List VDec.IR.Op} {env : List VDec.IR.Val} {K : List VDec.IR.Val → SepProp}
    (p1 p2 : BitVec 64)
    (hp1 : p1 = (VDec.IR.envGet env addrIdx).as64) (hp2 : p2 = p1 + 8#64) :
    (ptsToUninit p1 8 ∗ ptsToUninit p2 8 ∗
      ((ptsTo p1 .full (leBytes64 (VDec.IR.envGet env val1Idx).as64) ∗
        ptsTo p2 .full (leBytes64 (VDec.IR.envGet env val2Idx).as64)) -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab
      (.storePair64 addrIdx val1Idx val2Idx :: rest) env K := by
  subst hp1; subst hp2
  exact VDec.V2.wpOpsG_storePair64_split_uninit (A := VDec.V2.arm64V2Arch)

/-! ## 2. Address Arithmetic, Uninit Split/Merge, Reclaim, & Hiding Lemmas -/

theorem ab_add (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    (base + BitVec.ofNat 64 a) + BitVec.ofNat 64 b = base + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem ab_add_ofNat (base : BitVec 64) {a b c : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    base + BitVec.ofNat 64 (a + b) = base + BitVec.ofNat 64 c :=
  congrArg (base + ·) h

theorem ptsTo_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {bs : List (BitVec 8)}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsTo (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq bs ⊢
      ptsTo (base + BitVec.ofNat 64 c) dq bs :=
  Entails.of_eq (congrArg (fun p => ptsTo p dq bs) (ab_add base h))

theorem ptsToU8_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 8}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU8 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU8 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU8 p dq v) (ab_add base h))

theorem ptsToU16_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 16}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU16 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU16 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU16 p dq v) (ab_add base h))

theorem ptsToU32_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 32}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU32 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU32 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU32 p dq v) (ab_add base h))

theorem ptsToU64_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 64}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU64 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU64 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU64 p dq v) (ab_add base h))

theorem ptsToU128_ab_add (base : BitVec 64) {a b c : Nat} {dq : Dfrac} {v : BitVec 128}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToU128 (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) dq v ⊢
      ptsToU128 (base + BitVec.ofNat 64 c) dq v :=
  Entails.of_eq (congrArg (fun p => ptsToU128 p dq v) (ab_add base h))

theorem ptsToUninit_ab_add (base : BitVec 64) {a b c n : Nat}
    (h : BitVec.ofNat 64 (a + b) = BitVec.ofNat 64 c := by rfl) :
    ptsToUninit (base + BitVec.ofNat 64 a + BitVec.ofNat 64 b) n ⊢
      ptsToUninit (base + BitVec.ofNat 64 c) n :=
  Entails.of_eq (congrArg (fun p => ptsToUninit p n) (ab_add base h))

theorem u_split {p q : BitVec 64} {k m n : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit q n := by
  subst hk; subst hq
  simpa [Nat.add_sub_cancel_left] using
    VDec.V2.ptsToUninit_split2_zero (base := p) (total := m + n) (len := m) (Nat.le_add_right m n)

theorem u_split_ab0 {p : BitVec 64} {k m n : Nat} (hk : m + n = k := by rfl) :
    ptsToUninit p k ⊢ ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n :=
  u_split hk rfl

theorem u_split_ab {p : BitVec 64} {off k m n off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    ptsToUninit (p + BitVec.ofNat 64 off) k ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n :=
  u_split hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

theorem u_merge {p q : BitVec 64} {m n k : Nat} (hk : m + n = k)
    (hq : q = p + BitVec.ofNat 64 m) :
    (ptsToUninit p m ∗ ptsToUninit q n) ⊢ ptsToUninit p k := by
  subst hk; subst hq; exact ptsToUninit_merge

theorem u_merge_ab0 {p : BitVec 64} {m n k : Nat} (hk : m + n = k := by rfl) :
    (ptsToUninit p m ∗ ptsToUninit (p + BitVec.ofNat 64 m) n) ⊢ ptsToUninit p k :=
  u_merge hk rfl

theorem u_merge_ab {p : BitVec 64} {off m n k off2 : Nat}
    (hk : m + n = k := by rfl) (ho : off + m = off2 := by rfl) :
    (ptsToUninit (p + BitVec.ofNat 64 off) m ∗ ptsToUninit (p + BitVec.ofNat 64 off2) n) ⊢
      ptsToUninit (p + BitVec.ofNat 64 off) k :=
  u_merge hk (by subst ho; rw [BitVec.add_assoc]; congr 1; exact BitVec.ofNat_add off m)

theorem u_reclaim1 (p : BitVec 64) (b : BitVec 8) :
    ptsTo p .full [b] ⊢ |==> ptsToUninit p 1 :=
  ptsTo_reclaim_len 1 rfl

theorem u_reclaim2 (p : BitVec 64) (w : BitVec 16) :
    ptsTo p .full (leBytes16 w) ⊢ |==> ptsToUninit p 2 :=
  ptsTo_reclaim_len 2 (by simp [leBytes16])

theorem u_reclaim4 (p : BitVec 64) (w : BitVec 32) :
    ptsTo p .full (leBytes32 w) ⊢ |==> ptsToUninit p 4 :=
  ptsTo_reclaim_len 4 (by simp [leBytes32])

theorem u_reclaim8 (p : BitVec 64) (w : BitVec 64) :
    ptsTo p .full (leBytes64 w) ⊢ |==> ptsToUninit p 8 :=
  ptsTo_reclaim_len 8 (by simp [leBytes64])

theorem u_reclaim16 (p : BitVec 64) (w : BitVec 128) :
    ptsTo p .full (leBytes128 w) ⊢ |==> ptsToUninit p 16 :=
  ptsTo_reclaim_len 16 (by simp [leBytes128])

theorem hide_hyp {Q : SepProp} : Q ⊢ ∃ₛ K : SepProp, ⌜K ⊢ Q⌝ ∗ K :=
  Entails.trans (pure_sepConj_intro_left Entails.rfl Entails.rfl)
    (sepExists_intro (fun K => ⌜K ⊢ Q⌝ ∗ K) Q)

theorem sepAnd_fst {A B : SepProp} : (A ∧ₛ B) ⊢ A := AtomSep.sepAnd_elim_left A B
theorem sepAnd_snd {A B : SepProp} : (A ∧ₛ B) ⊢ B := AtomSep.sepAnd_elim_right A B
theorem sepAnd3_mid {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ B :=
  Entails.trans (AtomSep.sepAnd_elim_right A (B ∧ₛ C)) (AtomSep.sepAnd_elim_left B C)
theorem sepAnd3_thd {A B C : SepProp} : (A ∧ₛ (B ∧ₛ C)) ⊢ C :=
  Entails.trans (AtomSep.sepAnd_elim_right A (B ∧ₛ C)) (AtomSep.sepAnd_elim_right B C)

theorem ptsTo_split2 {p : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n : Nat}
    (hn : n ≤ bs.length) (hbnd : bs.length ≤ 2 ^ 64) :
    ptsTo p dq bs =
      (ptsTo p dq (bs.take n) ∗ ptsTo (p + BitVec.ofNat 64 n) dq (bs.drop n)) := by
  have h1 := ptsTo_append (addr := p) (dq := dq) (bs1 := bs.take n) (bs2 := bs.drop n)
    (by simp; omega)
  rw [List.take_append_drop, show (bs.take n).length = n by simp [hn]] at h1
  exact h1

theorem ptsTo_join_step {p q : BitVec 64} {dq : Dfrac} {a b : List (BitVec 8)}
    (hq : q = p + BitVec.ofNat 64 a.length) (hsum : a.length + b.length ≤ 2 ^ 64) :
    (ptsTo p dq a ∗ ptsTo q dq b) = ptsTo p dq (a ++ b) := by
  subst hq; exact (ptsTo_append hsum).symm

section V2WpAbi

variable {onExit : ProcessOutcome → Prop} {cfg : VDec.V2.CallCfg}
  {ctx : SepProp} [SepPersistent ctx] {mcs : Nat} {ab : AllocaId → BitVec 64}
  {argIdxs : List Nat} {rest : List VDec.IR.Op} {env : List VDec.IR.Val}
  {K : List VDec.IR.Val → SepProp}

theorem v2_wp_abi_0 (sym : VDec.IR.SymId) (nA : Nat) {abi : AbiSpec}
    (hs : abi.stackNeed ≤ mcs) (hok : AbiCallOk onExit (cfg.symAddr sym) ctx abi)
    (hchk : VDec.V2.CallCfg.checkCall cfg (some sym) nA 0
      (v1CallSpec nA 0 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true)
    (hlen : argIdxs.length = nA := by rfl)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs nA)
      ((cLocs nA).map (RegLoc.read rb))) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (cLocs nA) ((cLocs nA).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs 0) ((cLocs 0).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    (ctx ∗ (v1CallSpec nA 0 mcs abi).pre (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) ∗
      ((v1CallSpec nA 0 mcs abi).post (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) [] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.call sym argIdxs 0 0 :: rest) env K := by
  have hchk' : cfg.checkCall (some sym) argIdxs.length 0
      (v1CallSpec nA 0 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true := by rwa [hlen]
  iStart as [#hctx [hpreP hk]]
  iDestruct (fnSpecAt_v1 nA 0 mcs hs hok hpre hpost) with [#hctx] as #hfn
  iApply (VDec.V2.wpOpsG_call_0 (A := VDec.V2.arm64V2Arch) (v1CallSpec nA 0 mcs abi) hchk')
  iFrame

theorem v2_wp_abi_1 (sym : VDec.IR.SymId) (nA : Nat) {abi : AbiSpec}
    (hs : abi.stackNeed ≤ mcs) (hok : AbiCallOk onExit (cfg.symAddr sym) ctx abi)
    (hchk : VDec.V2.CallCfg.checkCall cfg (some sym) nA 1
      (v1CallSpec nA 1 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true)
    (hlen : argIdxs.length = nA := by rfl)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs nA)
      ((cLocs nA).map (RegLoc.read rb))) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (cLocs nA) ((cLocs nA).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs 1) ((cLocs 1).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    (ctx ∗ (v1CallSpec nA 1 mcs abi).pre (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) ∗
      (∀ₛ r0 : BitVec 64,
        (v1CallSpec nA 1 mcs abi).post
          (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) [.gpr r0] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest (.i64 r0 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.call sym argIdxs 1 0 :: rest) env K := by
  have hchk' : cfg.checkCall (some sym) argIdxs.length 1
      (v1CallSpec nA 1 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true := by rwa [hlen]
  iStart as [#hctx [hpreP hk]]
  iDestruct (fnSpecAt_v1 nA 1 mcs hs hok hpre hpost) with [#hctx] as #hfn
  iApply (VDec.V2.wpOpsG_call_1 (A := VDec.V2.arm64V2Arch) (v1CallSpec nA 1 mcs abi) hchk')
  iFrame; iIntros %r0; iSpecialize hk with r0; iExact hk

theorem v2_wp_abi_2 (sym : VDec.IR.SymId) (nA : Nat) {abi : AbiSpec}
    (hs : abi.stackNeed ≤ mcs) (hok : AbiCallOk onExit (cfg.symAddr sym) ctx abi)
    (hchk : VDec.V2.CallCfg.checkCall cfg (some sym) nA 2
      (v1CallSpec nA 2 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true)
    (hlen : argIdxs.length = nA := by rfl)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (cLocs nA)
      ((cLocs nA).map (RegLoc.read rb))) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (cLocs nA) ((cLocs nA).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs 2) ((cLocs 2).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    (ctx ∗ (v1CallSpec nA 2 mcs abi).pre (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) ∗
      (∀ₛ r0 r1 : BitVec 64,
        (v1CallSpec nA 2 mcs abi).post
          (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) [.gpr r0, .gpr r1] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest (.i64 r1 :: .i64 r0 :: env) K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.call sym argIdxs 2 0 :: rest) env K := by
  have hchk' : cfg.checkCall (some sym) argIdxs.length 2
      (v1CallSpec nA 2 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true := by rwa [hlen]
  iStart as [#hctx [hpreP hk]]
  iDestruct (fnSpecAt_v1 nA 2 mcs hs hok hpre hpost) with [#hctx] as #hfn
  iApply (VDec.V2.wpOpsG_call_2 (A := VDec.V2.arm64V2Arch) (v1CallSpec nA 2 mcs abi) hchk')
  iFrame; iIntros %r0 %r1; iSpecialize hk with r0 r1; iExact hk

theorem v2_wp_abi_sret (sym : VDec.IR.SymId) (nA : Nat) {abi : AbiSpec}
    (hs : abi.stackNeed ≤ mcs) (hok : AbiCallOk onExit (cfg.symAddr sym) ctx abi)
    (hchk : VDec.V2.CallCfg.checkCall cfg (some sym) (nA + 1) 0
      (v1CallSpecSret nA 0 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true)
    (hlen : argIdxs.length = nA + 1 := by rfl)
    (hpre : ∀ rb, abi.pre (CallSig.regsOfVals (.sret :: cLocs nA)
      ((.sret :: cLocs nA).map (RegLoc.read rb))) = abi.pre rb := by intro rb; rfl)
    (hpost : ∀ rb rb', abi.post rb rb' =
        abi.post (CallSig.regsOfVals (.sret :: cLocs nA)
            ((.sret :: cLocs nA).map (RegLoc.read rb)))
          (CallSig.regsOfVals (cLocs 0) ((cLocs 0).map (RegLoc.read rb'))) := by
      intro rb rb'; rfl) :
    (ctx ∗ (v1CallSpecSret nA 0 mcs abi).pre (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) ∗
      ((v1CallSpecSret nA 0 mcs abi).post
        (VDec.V2.abiValsOfVals (VDec.IR.envGetList env argIdxs)) [] -∗
        VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab rest env K)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit cfg ab (.call sym argIdxs 0 0 :: rest) env K := by
  have hchk' : cfg.checkCall (some sym) argIdxs.length 0
      (v1CallSpecSret nA 0 mcs abi).sig false (cfg.symSimdSig sym).1 0 = true := by rwa [hlen]
  iStart as [#hctx [hpreP hk]]
  iDestruct (fnSpecAt_v1Sret nA 0 mcs hs hok hpre hpost) with [#hctx] as #hfn
  iApply (VDec.V2.wpOpsG_call_0 (A := VDec.V2.arm64V2Arch) (v1CallSpecSret nA 0 mcs abi) hchk')
  iFrame

end V2WpAbi

end LibsignalBinary.Proofs.Cli.VDecIpmBase
