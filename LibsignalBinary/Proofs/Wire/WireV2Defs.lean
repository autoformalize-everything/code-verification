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
public import VerifiedLibraries.Mallocng
public import VerifiedLibraries.RustStd
public import VerifiedLibraries.MuslRust
public import LibsignalBinary.Proofs.Runtime.Defs
public import LibsignalBinary.Proofs.Wire.BytesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.V2Bridge -- proof-setup: allow-public-import

/-!
# ProofLib V2 Interop, Spatial Helpers & Call Tactics for `Wire` (`Wire.WireV2Defs`)

Re-exports the shared V2 live-veneer soundness wrapper and `AbiSpec` ↔ `CallSpec`
adapters from `LibsignalBinary.Proofs.V2Bridge`, and provides fast `ArgsMatchSig` unpackers,
`liveVen` builders, shared alignment / `ptsToU64` / `ptsToUninit` / BitVec lemmas,
and V2 atomic/allocator call helpers for `Wire`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Wire.WireV2Defs

open Arm64 (countLeadingZeros leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails AbiSpec AbiCallOk
  ptsTo ptsToU8 ptsToU64 ptsToUninit pers_dup
  sepConj_mono pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_mono bupd_sepConj ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.ObjLink (LinkPlacement AtomId)
open AtomSep.ABI.V2 (RegLoc CallSpec FnSpecAt)
open VerifiedLibraries.Mallocng (freeBlockBudgetSpec)
open VerifiedLibraries.RustStd (rustNoAllocShimSpec rdlAllocSpec)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open LibsignalBinary.Proofs.Runtime.Defs (aarch64Ldadd8Spec aarch64Cas8AcqRelSpec)
open LibsignalBinary.Proofs.Wire.BytesDefs (bytesMutOrigCapRepr bytesMutInlineData)
open VDec.IR (Val)
open VDec.V2 (ArgsMatchSig ArgsMatchLocs)

export LibsignalBinary.Proofs.V2Bridge (
  abiC abiSret fnSpecAt_of_abi liftFn_sound_liveVen liftFn_abi_liveVen
)

/-! ## 1. Fast `ArgsMatchSig` Unpackers & Live-Veneer Builders -/

private theorem argsMatchLocs_cons_gpr {l : RegLoc} {ls : List RegLoc} {v : Val} {vs : List Val}
    (hl : (∃ i, l = .x i) ∨ l = .sret) (h : ArgsMatchLocs (l :: ls) (v :: vs)) :
    (∃ x : BitVec 64, v = .i64 x) ∧ ArgsMatchLocs ls vs := by
  rcases hl with ⟨_, rfl⟩ | rfl <;> cases v <;> first | exact ⟨⟨_, rfl⟩, h.2⟩ | exact False.elim h.1

private theorem argsMatchLocs_pop_x {i : Fin 8} {ls : List RegLoc} {args : List Val}
    (h : ArgsMatchLocs (.x i :: ls) args) :
    ∃ (x : BitVec 64) (rest : List Val), args = .i64 x :: rest ∧ ArgsMatchLocs ls rest := by
  rcases args with _ | ⟨v, rest⟩; · cases h
  obtain ⟨⟨x, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inl ⟨i, rfl⟩) h
  exact ⟨x, rest, rfl, h2⟩

private theorem argsMatchLocs_pop_sret {ls : List RegLoc} {args : List Val}
    (h : ArgsMatchLocs (.sret :: ls) args) :
    ∃ (x : BitVec 64) (rest : List Val), args = .i64 x :: rest ∧ ArgsMatchLocs ls rest := by
  rcases args with _ | ⟨v, rest⟩; · cases h
  obtain ⟨⟨x, rfl⟩, h2⟩ := argsMatchLocs_cons_gpr (.inr rfl) h
  exact ⟨x, rest, rfl, h2⟩

private theorem argsMatchLocs_nil_iff {args : List Val} (h : ArgsMatchLocs [] args) : args = [] := by
  cases args with | nil => rfl | cons _ _ => exact False.elim h

theorem argsMatch_c1 {nRets stk : Nat} {args : List Val} (h : ArgsMatchSig (.c 1 nRets stk) args) :
    ∃ a0 : BitVec 64, args = [.i64 a0] := by
  obtain ⟨a0, _, rfl, h1⟩ := argsMatchLocs_pop_x (h : ArgsMatchLocs [.x 0] args)
  rw [argsMatchLocs_nil_iff h1]; exact ⟨a0, rfl⟩

theorem argsMatch_c2 {nRets stk : Nat} {args : List Val} (h : ArgsMatchSig (.c 2 nRets stk) args) :
    ∃ a0 a1 : BitVec 64, args = [.i64 a0, .i64 a1] := by
  obtain ⟨a0, _, rfl, h1⟩ := argsMatchLocs_pop_x (h : ArgsMatchLocs [.x 0, .x 1] args)
  obtain ⟨a1, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  rw [argsMatchLocs_nil_iff h2]; exact ⟨a0, a1, rfl⟩

theorem argsMatch_c3 {nRets stk : Nat} {args : List Val} (h : ArgsMatchSig (.c 3 nRets stk) args) :
    ∃ a0 a1 a2 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2] := by
  obtain ⟨a0, _, rfl, h1⟩ := argsMatchLocs_pop_x (h : ArgsMatchLocs [.x 0, .x 1, .x 2] args)
  obtain ⟨a1, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  obtain ⟨a2, _, rfl, h3⟩ := argsMatchLocs_pop_x h2
  rw [argsMatchLocs_nil_iff h3]; exact ⟨a0, a1, a2, rfl⟩

theorem argsMatch_c4 {nRets stk : Nat} {args : List Val} (h : ArgsMatchSig (.c 4 nRets stk) args) :
    ∃ a0 a1 a2 a3 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3] := by
  obtain ⟨a0, _, rfl, h1⟩ := argsMatchLocs_pop_x (h : ArgsMatchLocs [.x 0, .x 1, .x 2, .x 3] args)
  obtain ⟨a1, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  obtain ⟨a2, _, rfl, h3⟩ := argsMatchLocs_pop_x h2
  obtain ⟨a3, _, rfl, h4⟩ := argsMatchLocs_pop_x h3
  rw [argsMatchLocs_nil_iff h4]; exact ⟨a0, a1, a2, a3, rfl⟩

theorem argsMatch_c5 {nRets stk : Nat} {args : List Val} (h : ArgsMatchSig (.c 5 nRets stk) args) :
    ∃ a0 a1 a2 a3 a4 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4] := by
  obtain ⟨a0, _, rfl, h1⟩ := argsMatchLocs_pop_x (h : ArgsMatchLocs [.x 0, .x 1, .x 2, .x 3, .x 4] args)
  obtain ⟨a1, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  obtain ⟨a2, _, rfl, h3⟩ := argsMatchLocs_pop_x h2
  obtain ⟨a3, _, rfl, h4⟩ := argsMatchLocs_pop_x h3
  obtain ⟨a4, _, rfl, h5⟩ := argsMatchLocs_pop_x h4
  rw [argsMatchLocs_nil_iff h5]; exact ⟨a0, a1, a2, a3, a4, rfl⟩

theorem argsMatch_c6 {nRets stk : Nat} {args : List Val} (h : ArgsMatchSig (.c 6 nRets stk) args) :
    ∃ a0 a1 a2 a3 a4 a5 : BitVec 64, args = [.i64 a0, .i64 a1, .i64 a2, .i64 a3, .i64 a4, .i64 a5] := by
  obtain ⟨a0, _, rfl, h1⟩ := argsMatchLocs_pop_x (h : ArgsMatchLocs [.x 0, .x 1, .x 2, .x 3, .x 4, .x 5] args)
  obtain ⟨a1, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  obtain ⟨a2, _, rfl, h3⟩ := argsMatchLocs_pop_x h2
  obtain ⟨a3, _, rfl, h4⟩ := argsMatchLocs_pop_x h3
  obtain ⟨a4, _, rfl, h5⟩ := argsMatchLocs_pop_x h4
  obtain ⟨a5, _, rfl, h6⟩ := argsMatchLocs_pop_x h5
  rw [argsMatchLocs_nil_iff h6]; exact ⟨a0, a1, a2, a3, a4, a5, rfl⟩

theorem argsMatch_sret1 {stk : Nat} {args : List Val} (h : ArgsMatchSig (.sret 1 stk) args) :
    ∃ s0 a0 : BitVec 64, args = [.i64 s0, .i64 a0] := by
  obtain ⟨s0, _, rfl, h1⟩ := argsMatchLocs_pop_sret (h : ArgsMatchLocs [.sret, .x 0] args)
  obtain ⟨a0, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  rw [argsMatchLocs_nil_iff h2]; exact ⟨s0, a0, rfl⟩

theorem argsMatch_sret2 {stk : Nat} {args : List Val} (h : ArgsMatchSig (.sret 2 stk) args) :
    ∃ s0 a0 a1 : BitVec 64, args = [.i64 s0, .i64 a0, .i64 a1] := by
  obtain ⟨s0, _, rfl, h1⟩ := argsMatchLocs_pop_sret (h : ArgsMatchLocs [.sret, .x 0, .x 1] args)
  obtain ⟨a0, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  obtain ⟨a1, _, rfl, h3⟩ := argsMatchLocs_pop_x h2
  rw [argsMatchLocs_nil_iff h3]; exact ⟨s0, a0, a1, rfl⟩

theorem argsMatch_sret3 {stk : Nat} {args : List Val} (h : ArgsMatchSig (.sret 3 stk) args) :
    ∃ s0 a0 a1 a2 : BitVec 64, args = [.i64 s0, .i64 a0, .i64 a1, .i64 a2] := by
  obtain ⟨s0, _, rfl, h1⟩ := argsMatchLocs_pop_sret (h : ArgsMatchLocs [.sret, .x 0, .x 1, .x 2] args)
  obtain ⟨a0, _, rfl, h2⟩ := argsMatchLocs_pop_x h1
  obtain ⟨a1, _, rfl, h3⟩ := argsMatchLocs_pop_x h2
  obtain ⟨a2, _, rfl, h4⟩ := argsMatchLocs_pop_x h3
  rw [argsMatchLocs_nil_iff h4]; exact ⟨s0, a0, a1, a2, rfl⟩

theorem liveVen_of_eq {pl : LinkPlacement} {id : AtomId} {live offs : List Nat}
    (heq : live = offs) (h : ∀ off ∈ offs, pl.veneerAt id off = none) :
    ∀ off ∈ live, pl.veneerAt id off = none := heq ▸ h

theorem liveVen_nil {pl : LinkPlacement} {id : AtomId} :
    ∀ off ∈ ([] : List Nat), pl.veneerAt id off = none := fun _ hm => nomatch hm

theorem liveVen_cons {pl : LinkPlacement} {id : AtomId} {o : Nat} {os : List Nat}
    (h1 : pl.veneerAt id o = none) (h2 : ∀ off ∈ os, pl.veneerAt id off = none) :
    ∀ off ∈ o :: os, pl.veneerAt id off = none := fun _ hm => (List.mem_cons.mp hm).elim (· ▸ h1) (h2 _)

macro "liveVen" "[" offs:term,* "]" "[" ps:term,* "]" : term => do
  let body ← ps.getElems.foldrM (fun p acc => `(liveVen_cons $p $acc)) (← `(liveVen_nil))
  `(liveVen_of_eq (offs := [$offs,*]) (by decide) $body)

/-! ## 2. Shared Alignment, Spatial, & BitVec Helpers -/

theorem persistent_dup5 {P Q1 Q2 Q3 Q4 Q5 : SepProp} [SepPersistent P]
    (h1 : P ⊢ Q1) (h2 : P ⊢ Q2) (h3 : P ⊢ Q3) (h4 : P ⊢ Q4) (h5 : P ⊢ Q5) :
    P ⊢ (Q1 ∗ Q2 ∗ Q3 ∗ Q4 ∗ Q5) := by
  have hd : P ⊢ P ∗ P := Entails.of_eq (pers_dup P)
  refine Entails.trans hd (Entails.trans (sepConj_mono h1 hd) ?_)
  refine sepConj_mono Entails.rfl (Entails.trans (sepConj_mono h2 hd) ?_)
  refine sepConj_mono Entails.rfl (Entails.trans (sepConj_mono h3 hd) ?_)
  exact sepConj_mono Entails.rfl (sepConj_mono h4 h5)

theorem isAligned_X64_of_mod8 {p : BitVec 64} (h : p.toNat % 8 = 0) :
    Arm64.MemWidth.X64.isAligned p = true := by
  dsimp [Arm64.MemWidth.isAligned]; rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (7#64 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, show (0#64 : BitVec 64).toNat = 0 from rfl]; exact h

theorem ptsToU64_to_uninit8 (addr v : BitVec 64) :
    ptsToU64 addr .full v ⊢ |==> ptsToUninit addr 8 := by
  have hlen : (leBytes64 v).length = 8 := by simp
  unfold ptsToU64; rw [← hlen]; exact ptsTo_uninit_of_full addr (leBytes64 v)

theorem ptsToU64_triple_to_uninit24 (addr w0 w1 w2 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2) ⊢
      |==> ptsToUninit addr 24 := by
  refine Entails.trans
    (sepConj_mono (ptsToU64_to_uninit8 addr w0)
      (sepConj_mono (ptsToU64_to_uninit8 _ w1) (ptsToU64_to_uninit8 _ w2))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by omega), ptsToUninit_add (by omega),
      BitVec.add_assoc]; exact Entails.rfl

theorem ptsToU64_five_to_uninit40 (addr w0 w1 w2 w3 w4 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1 ∗ ptsToU64 (addr + 16#64) .full w2 ∗
     ptsToU64 (addr + 24#64) .full w3 ∗ ptsToU64 (addr + 32#64) .full w4) ⊢
      |==> ptsToUninit addr 40 := by
  refine Entails.trans
    (sepConj_mono (ptsToU64_to_uninit8 addr w0)
      (sepConj_mono (ptsToU64_to_uninit8 _ w1)
        (sepConj_mono (ptsToU64_to_uninit8 _ w2)
          (sepConj_mono (ptsToU64_to_uninit8 _ w3) (ptsToU64_to_uninit8 _ w4))))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _)))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (sepConj_mono Entails.rfl (bupd_sepConj _ _))) ?_
  refine Entails.trans (sepConj_mono Entails.rfl (bupd_sepConj _ _))
    (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_))
  rw [show (40 : Nat) = 8 + (8 + (8 + (8 + 8))) from rfl]
  iterate 4 (rw [ptsToUninit_add (by omega)])
  simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl

theorem ptsToUninit_split24 (p : BitVec 64) :
    ptsToUninit p 24 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8) := by
  rw [show (24 : Nat) = 8 + (8 + 8) from rfl, ptsToUninit_add (by omega), ptsToUninit_add (by omega), BitVec.add_assoc]; rfl

theorem ptsToU64_pair_eq (addr a b : BitVec 64) :
    ptsTo addr .full (leBytes64 a ++ leBytes64 b) = (ptsToU64 addr .full a ∗ ptsToU64 (addr + 8#64) .full b) := by
  simpa [ptsToU64] using AtomSep.ptsTo_append (addr := addr) (dq := .full) (bs1 := leBytes64 a) (bs2 := leBytes64 b) (by simp)

theorem ptsToU64_pair_at16_eq (addr a b : BitVec 64) :
    ptsTo (addr + 16#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (addr + 16#64) .full a ∗ ptsToU64 (addr + 24#64) .full b) := by
  rw [ptsToU64_pair_eq, BitVec.add_assoc]; rfl

theorem add_neg_one_eq_sub_one (x : BitVec 64) : x + 0xffffffffffffffff#64 = x - 1#64 := by bv_omega

theorem shared_plus_mod8 {p : BitVec 64} {k : Nat} (hk : k % 8 = 0)
    (hal : p.toNat % 8 = 0) (hbnd : p.toNat + k < 2 ^ 64) :
    (p + BitVec.ofNat 64 k).toNat % 8 = 0 := by
  have hklt : k < 2 ^ 64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hklt, Nat.mod_eq_of_lt hbnd]; omega

theorem inline_data_zero_off_eq (cap : BitVec 64) :
    (1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) = bytesMutInlineData 0#64 cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

theorem inline_data_off_eq (off cap : BitVec 64) :
    ((1#64 ||| ((let raw := 64#64 - BitVec.ofNat 64 (countLeadingZeros (cap >>> 10))
      if decide (raw < 7#64) then raw else 7#64) <<< 2)) + (off <<< 5)) = bytesMutInlineData off cap := by
  simp [bytesMutInlineData, bytesMutOrigCapRepr]

theorem entails_pure_and_left {P Q : Prop} {R : SepProp} :
    (⌜P ∧ Q⌝ ∗ R) ⊢ (⌜P⌝ ∗ R) :=
  pure_sepConj_elim_left fun h => pure_sepConj_intro_left h.1 Entails.rfl

/-! ## 3. Shared V2 Atomic `CallSpec`s, `FnSpecAt` Adapters & Call Tactics -/

/-- V2 `CallSpec` for `__aarch64_ldadd8_{rel,relax}(val : x0, ptr : x1)`. -/
@[expose] def ldadd8CallSpec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) : CallSpec where
  sig  := .c 2 1 0
  pre  := fun args =>
    ⌜(CallSpec.a64 args 1).toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 1) .full old0
  post := fun args rets =>
    ⌜CallSpec.a64 rets 0 = old0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 1) .full (old0 + CallSpec.a64 args 0)

/-- V2 `CallSpec` for `__aarch64_cas8_acq_rel(expected : x0, desired : x1, ptr : x2)`. -/
@[expose] def cas8CallSpec (lseAddr : BitVec 64) (dqLse : Dfrac)
    (lseFlag : BitVec 8) (old0 : BitVec 64) : CallSpec where
  sig  := .c 3 1 0
  pre  := fun args =>
    ⌜(CallSpec.a64 args 2).toNat % 8 = 0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 2) .full old0
  post := fun args rets =>
    ⌜CallSpec.a64 rets 0 = old0⌝ ∗
    ptsToU8 lseAddr dqLse lseFlag ∗
    ptsToU64 (CallSpec.a64 args 2) .full
      (if old0 == CallSpec.a64 args 0 then CallSpec.a64 args 1 else old0)

macro "fnSpecAt_c" nArgs:term:max nRets:term:max h:term:max : term =>
  `(LibsignalBinary.Proofs.V2Bridge.fnSpecAt_of_abi
      (spec := LibsignalBinary.Proofs.V2Bridge.abiC $nArgs $nRets _)
      (fun _ => AtomSep.Entails.rfl) (fun _ _ => AtomSep.Entails.rfl) $h)

theorem fnSpecAt_ldadd {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {old0 : BitVec 64}
    (h : AbiCallOk onExit addr ctx (aarch64Ldadd8Spec lseAddr dqLse lseFlag old0)) :
    ctx ⊢ FnSpecAt onExit addr (ldadd8CallSpec lseAddr dqLse lseFlag old0) :=
  fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) h

theorem fnSpecAt_cas {onExit : ProcessOutcome → Prop} {addr : BitVec 64} {ctx : SepProp}
    [SepPersistent ctx] {lseAddr : BitVec 64} {dqLse : Dfrac} {lseFlag : BitVec 8} {old0 : BitVec 64}
    (h : AbiCallOk onExit addr ctx (aarch64Cas8AcqRelSpec lseAddr dqLse lseFlag old0)) :
    ctx ⊢ FnSpecAt onExit addr (cas8CallSpec lseAddr dqLse lseFlag old0) :=
  fnSpecAt_of_abi (fun _ => Entails.rfl) (fun _ _ => entails_pure_and_left) h

macro "v2_dsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| dsimp only [$ts,*, LibsignalBinary.Proofs.V2Bridge.abiC,
      LibsignalBinary.Proofs.V2Bridge.abiSret, AtomSep.ABI.V2.CallSpec.a64,
      AtomSep.ABI.V2.CallSpec.listGetD, AtomSep.ABI.V2.AbiVal.as64,
      VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
      VDec.IR.IRFn.markDeadBlocks, VDec.IR.allocasUninit])

macro "v2_call_dsimp" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| dsimp only [$ts,*, LibsignalBinary.Proofs.V2Bridge.abiC,
      AtomSep.ABI.V2.CallSpec.a64, AtomSep.ABI.V2.CallSpec.listGetD,
      AtomSep.ABI.V2.AbiVal.as64])

macro "bv_bit_absurd" hbit:ident hbr:ident : tactic =>
  `(tactic| (exfalso; rw [BitVec.getLsbD_eq_getElem (by omega)] at $hbit:ident; simp [$hbit:term] at $hbr:ident))

macro "v2_call_shim" : tactic =>
  `(tactic| (
    wp_call (LibsignalBinary.Proofs.V2Bridge.abiC 0 0 VerifiedLibraries.RustStd.rustNoAllocShimSpec)
    dsimp only [LibsignalBinary.Proofs.V2Bridge.abiC, VerifiedLibraries.RustStd.rustNoAllocShimSpec]
    iSplitL []; · iPureIntro
    iIntros _))

macro "v2_call_ldadd" spec:ident "," hlse:ident hrc:ident "," hal:term ","
    rv:ident hlse':ipat hrc':ipat : tactic => do
  let specL ← `(Lean.Parser.Tactic.simpLemma| $spec:term)
  `(tactic| (
    wp_call $spec
    v2_call_dsimp [$specL, LibsignalBinary.Proofs.Wire.WireV2Defs.ldadd8CallSpec]
    iSplitL [$hlse $hrc]
    · iSplit; · exact $hal
      iFrame
    iIntros %$rv [hrv_p [$hlse' $hrc']]
    iDestruct hrv_p as %hrv_p; rw [hrv_p]))

macro "v2_call_cas" spec:ident "," hlse:ident hrc:ident "," hal:term ","
    rv:ident hlse':ipat hrc':ipat : tactic => do
  let specL ← `(Lean.Parser.Tactic.simpLemma| $spec:term)
  `(tactic| (
    wp_call $spec
    v2_call_dsimp [$specL, LibsignalBinary.Proofs.Wire.WireV2Defs.cas8CallSpec]
    iSplitL [$hlse $hrc]
    · iSplit; · exact $hal
      iFrame
    iIntros %$rv [hrv_p [$hlse' $hrc']]
    iDestruct hrv_p as %hrv_p; rw [hrv_p]))

macro "v2_call_dealloc" spec:ident "," hu:ident hblk:ident hheap:ident "," hnz:term ","
    hheap':ipat : tactic => do
  let specL ← `(Lean.Parser.Tactic.simpLemma| $spec:term)
  `(tactic| (
    wp_call (LibsignalBinary.Proofs.V2Bridge.abiC 3 0 $spec)
    · exact Nat.le_refl _
    v2_call_dsimp [$specL, VerifiedLibraries.Mallocng.freeBlockBudgetSpec]
    iSplitL [$hu $hblk $hheap]
    · iSplit; · exact ⟨rfl, $hnz⟩
      iFrame
    iIntros $hheap'))

macro "v2_tail_dealloc" spec:ident "," hints:ident "," hu:ident hblk:ident hheap:ident ","
    hnz:term : tactic => do
  let specL ← `(Lean.Parser.Tactic.simpLemma| $spec:term)
  let hintsL ← `(Lean.Parser.Tactic.simpLemma| $hints:term)
  `(tactic| (
    wp_tail_call (LibsignalBinary.Proofs.V2Bridge.abiC 3 0 $spec)
    · dsimp only [$specL, VerifiedLibraries.Mallocng.freeBlockBudgetSpec,
        LibsignalBinary.Proofs.V2Bridge.abiC, AtomSep.ABI.V2.CallSig.c, $hintsL]; omega
    v2_call_dsimp [$specL, VerifiedLibraries.Mallocng.freeBlockBudgetSpec]
    iSplitL [$hu $hblk $hheap]
    · iSplit; · exact ⟨rfl, $hnz⟩
      iFrame
    iIntros %_ret hpost
    iFrame))

macro "v2_call_alloc" spec:ident "," hheap:ident "," hp:tacticSeq ","
    ptr:ident hnz:ident hal:ident hva:ident h64:ident hu:ipat hblk:ipat hheap':ipat : tactic => do
  let specL ← `(Lean.Parser.Tactic.simpLemma| $spec:term)
  `(tactic| (
    wp_call (LibsignalBinary.Proofs.V2Bridge.abiC 2 1 $spec)
    · exact Nat.le_refl _
    v2_call_dsimp [$specL, VerifiedLibraries.RustStd.rdlAllocSpec]
    iSplitL [$hheap]
    · iSplit; · ($hp)
      iFrame
    iIntros %$ptr [hnew_p [$hu [$hblk $hheap']]]
    iDestruct hnew_p as %hnew_p; rcases hnew_p with ⟨$hnz, $hal, $hva, $h64⟩))

macro "v2_call_memcpy" spec:ident "," hsrc:ident hbuf:ident "," hp:tacticSeq ","
    hdst:ipat hsrc':ipat : tactic => do
  let specL ← `(Lean.Parser.Tactic.simpLemma| $spec:term)
  `(tactic| (
    wp_call (LibsignalBinary.Proofs.V2Bridge.abiC 3 1 $spec)
    v2_call_dsimp [$specL, VerifiedLibraries.MuslRust.memcpyUninitSpec]
    iSplitL [$hsrc $hbuf]
    · iSplit; · ($hp)
      iFrame
    iIntros %_mc [$hdst [$hsrc' _]]))

end LibsignalBinary.Proofs.Wire.WireV2Defs
