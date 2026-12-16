/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false

/-!
# Musl `__procfdname` & `__libc_calloc` Machine Proofs

Placement-generic AtomSep specifications and proofs for:
- `__procfdname` (38 insns, 0 stack): formats `"/proc/self/fd/<u32>\0"` into caller buffer
- `__libc_calloc` (56 insns, 48B stack): overflow check (`ENOMEM`), `__libc_malloc` OOM,
  `__malloc_allzerop` zero-copy fast path, and small (`≤ 0xfff`) `memset` tail-call path
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Pure Models & Public Specifications -/

public section

/-- Pure decimal digits of a positive natural number (non-empty, most-significant first). -/
@[expose] def decimalDigitsPos (n : Nat) : List (BitVec 8) :=
  if h : n < 10 then [BitVec.ofNat 8 (n + 0x30)]
  else decimalDigitsPos (n / 10) ++ [BitVec.ofNat 8 (n % 10 + 0x30)]
termination_by n

/-- Pure output bytes of `__procfdname(buf, fd)`: `"/proc/self/fd/<fd>\0"`. -/
@[expose] def procfdnameBytes (fd : BitVec 32) : List (BitVec 8) :=
  leBytes64 0x65732f636f72702f#64 ++
  leBytes32 0x662f666c#32 ++
  leBytes16 0x2f64#16 ++
  decimalDigitsPos fd.toNat ++ [0#8]

/-- `__procfdname(buf, fd)` when `fd = 0`: writes `"/proc/self/fd/0\0"` (16 bytes). -/
@[expose] def procfdnameZeroSpec (buf : BitVec 64)
    (b0 b8 b12 b14 : List (BitVec 8)) : AbiSpec :=
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x0 = buf ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧
        b0.length = 8 ∧ b8.length = 4 ∧ b12.length = 2 ∧ b14.length = 2⌝ ∗
      ptsTo buf .full b0 ∗
      ptsTo (buf + 8#64) .full b8 ∗
      ptsTo (buf + 12#64) .full b12 ∗
      ptsTo (buf + 14#64) .full b14,
    post := fun _ _ =>
      ptsTo buf .full (leBytes64 0x65732f636f72702f#64) ∗
      ptsTo (buf + 8#64) .full (leBytes32 0x662f666c#32) ∗
      ptsTo (buf + 12#64) .full (leBytes16 0x2f64#16) ∗
      ptsTo (buf + 14#64) .full (leBytes16 0x0030#16) }

/-- `__procfdname(buf, fd)` for general `fd > 0`: writes `"/proc/self/fd/"` + decimal digits + NUL. -/
@[expose] def procfdnamePosSpec (buf : BitVec 64) (fd : BitVec 32)
    (b0 b8 b12 tailOld : List (BitVec 8)) : AbiSpec :=
  let digs := decimalDigitsPos fd.toNat
  { stackNeed := 0,
    pre := fun rb =>
      ⌜rb.x0 = buf ∧ BitVec.truncate 32 rb.x1 = fd ∧ fd ≠ 0#32 ∧
        b0.length = 8 ∧ b8.length = 4 ∧ b12.length = 2 ∧ tailOld.length = digs.length + 1⌝ ∗
      ptsTo buf .full b0 ∗
      ptsTo (buf + 8#64) .full b8 ∗
      ptsTo (buf + 12#64) .full b12 ∗
      ptsTo (buf + 14#64) .full tailOld,
    post := fun _ _ =>
      ptsTo buf .full (leBytes64 0x65732f636f72702f#64) ∗
      ptsTo (buf + 8#64) .full (leBytes32 0x662f666c#32) ∗
      ptsTo (buf + 12#64) .full (leBytes16 0x2f64#16) ∗
      ptsTo (buf + 14#64) .full (digs ++ [0#8]) }

/-- `__libc_calloc(m, n)` on `m * n` overflow (`n ≠ 0 ∧ (m.toNat * n.toNat) / 2^64 ≠ 0`):
    sets `errno = ENOMEM (12)` and returns `0`. -/
@[expose] def libcCallocOverflowSpec (m n errPtr : BitVec 64)
    (errStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + errStk,
    pre := fun rb =>
      ⌜rb.x0 = m ∧ rb.x1 = n ∧ n ≠ 0#64 ∧ 2 ^ 64 ≤ m.toNat * n.toNat⌝ ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = 0#64⌝ ∗ ptsTo errPtr .full (leBytes32 12#32) ∗ Q }

/-- `__libc_calloc(m, n)` when `__libc_malloc` returns `0` (OOM). -/
@[expose] def libcCallocOomSpec (m n : BitVec 64) (malStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + malStk,
    pre := fun rb =>
      ⌜rb.x0 = m ∧ rb.x1 = n ∧ m.toNat * n.toNat < 2 ^ 64⌝ ∗ P,
    post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q }

/-- `__libc_calloc(m, n)` fast path: `__malloc_replaced = 0` and `__malloc_allzerop(p) ≠ 0`,
    returning `p` without calling `memset`. -/
@[expose] def libcCallocAllzeroSpec (pl : LinkPlacement) (m n p : BitVec 64)
    (dqRep : Dfrac) (malStk azStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := 48 + max malStk azStk,
    pre := fun rb =>
      ⌜rb.x0 = m ∧ rb.x1 = n ∧ m.toNat * n.toNat < 2 ^ 64 ∧ p ≠ 0#64⌝ ∗
      ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = p⌝ ∗
      ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ Q }

/-- `__libc_calloc(m, n)` small zeroing path (`m * n ≤ 0xfff`, `__malloc_replaced = 0`,
    `__malloc_allzerop = 0`): tail-calls `memset(p, 0, m * n)`. -/
@[expose] def libcCallocSmallMemsetSpec (pl : LinkPlacement) (m n p : BitVec 64)
    (dqRep : Dfrac) (malStk azStk memStk : Nat) (P Q : SepProp) : AbiSpec :=
  { stackNeed := max (48 + max malStk azStk) memStk,
    pre := fun rb =>
      ⌜rb.x0 = m ∧ rb.x1 = n ∧ m.toNat * n.toNat < 2 ^ 64 ∧ p ≠ 0#64 ∧ (n * m).toNat ≤ 0xfff⌝ ∗
      ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = p⌝ ∗
      ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ Q }

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_cp (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem split_ptsToUninit_48_cp (base : BitVec 64) :
    ptsToUninit base 48 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16 := by
  have h1 := ptsToUninit_split base 16 32 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 16 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  rw [ha1] at h2
  have heq : ptsToUninit base 48 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16) :=
    calc ptsToUninit base 48 = ptsToUninit base (16 + 32) := rfl
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) (16 + 16)) := h1
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) 16) := by rw [h2]
  rw [heq]; exact Entails.rfl

private theorem umulh_shr_eq_zero_of_lt (m n : BitVec 64) (h : m.toNat * n.toNat < 2 ^ 64) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 m * BitVec.zeroExtend 128 n) >>> 64) = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  have hm : m.toNat < 2 ^ 64 := m.isLt
  have hn : n.toNat < 2 ^ 64 := n.isLt
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : m.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : n.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : m.toNat * n.toNat < 2 ^ 128),
      Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]

private theorem umulh_shr_ne_zero_of_ge (m n : BitVec 64) (h : 2 ^ 64 ≤ m.toNat * n.toNat) :
    BitVec.truncate 64 ((BitVec.zeroExtend 128 m * BitVec.zeroExtend 128 n) >>> 64) ≠ 0#64 := by
  have hm : m.toNat < 2 ^ 64 := m.isLt
  have hn : n.toNat < 2 ^ 64 := n.isLt
  have hmul : m.toNat * n.toNat < 2 ^ 128 := by
    have : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    have := Nat.mul_lt_mul'' hm hn
    omega
  have h1 : 0 < (m.toNat * n.toNat) / 2 ^ 64 := Nat.div_pos h (by decide)
  have h2 : (m.toNat * n.toNat) / 2 ^ 64 < 2 ^ 64 := by
    have := Nat.mul_lt_mul'' hm hn
    exact Nat.div_lt_of_lt_mul this
  intro heq
  have h3 := congrArg BitVec.toNat heq
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
    BitVec.toNat_mul, BitVec.toNat_ofNat] at h3
  rw [Nat.mod_eq_of_lt (by omega : m.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt (by omega : n.toNat < 2 ^ 128),
      Nat.mod_eq_of_lt hmul,
      Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h2] at h3
  omega

/-! ## 3. Machine-Code Proofs: `__procfdname` -/

private theorem procfdname_zero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (buf : BitVec 64) (b0 b8 b12 b14 : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr procfdnameAtom.id)
      (CodeAtomLoaded procfdnameAtom pl)
      (procfdnameZeroSpec buf b0 b8 b12 b14) := by
  intro rb0 cap hsp hcap
  dsimp only [procfdnameZeroSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = buf ∧ BitVec.truncate 32 rb0.x1 = 0#32 ∧
      b0.length = 8 ∧ b8.length = 4 ∧ b12.length = 2 ∧ b14.length = 2⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hb0, hb8, hb12, hb14⟩ => ?_)
  rw [← hx0]
  have hb14s : ptsTo (rb0.x0 + 14#64) .full b14 =
      ptsTo (rb0.x0 + 14#64) .full (b14.take 1) ∗ ptsTo (rb0.x0 + 15#64) .full (b14.drop 1) := by
    have hlen : (b14.take 1).length + (b14.drop 1).length ≤ 2 ^ 64 := by
      rw [List.length_take, List.length_drop]; omega
    have happ := @ptsTo_append (rb0.x0 + 14#64) .full (b14.take 1) (b14.drop 1) hlen
    rw [List.take_append_drop, List.length_take, Nat.min_eq_left (by omega : 1 ≤ b14.length)] at happ
    have ha : rb0.x0 + 14#64 + BitVec.ofNat 64 1 = rb0.x0 + 15#64 := by bv_omega
    rw [ha] at happ; exact happ
  have h14takeLen : (b14.take 1).length = 1 := by rw [List.length_take]; omega
  rw [hb14s]
  sym_steps
  have h14re : (ptsTo (rb0.x0 + 14#64) .full [0#8] ∗ ptsTo (rb0.x0 + 15#64) .full (b14.drop 1)) ⊢
      ptsTo (rb0.x0 + 14#64) .full (0#8 :: b14.drop 1) := by
    have hlen : ([0#8] : List (BitVec 8)).length + (b14.drop 1).length ≤ 2 ^ 64 := by
      rw [List.length_drop]; simp; omega
    have happ := @ptsTo_append (rb0.x0 + 14#64) .full [0#8] (b14.drop 1) hlen
    simp only [List.length_cons, List.length_nil, Nat.zero_add, List.cons_append, List.nil_append] at happ
    have ha : rb0.x0 + 14#64 + BitVec.ofNat 64 1 = rb0.x0 + 15#64 := by bv_omega
    rw [ha] at happ; rw [← happ]; exact Entails.rfl
  have h14len2 : (0#8 :: b14.drop 1).length = 2 := by simp [hb14]
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x0 + 14#64) .full (0#8 :: b14.drop 1) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono h14re Entails.rfl)) ?_
  have hx1z : (BitVec.truncate 32 rb0.x1 == 0#32) = true := by rw [hx1]; rfl
  sym_branch
  sym_steps
  sym_ret

/-! ## 4. Machine-Code Proofs: `__libc_calloc` -/

private theorem libc_calloc_overflow_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (m n errPtr : BitVec 64) (oldErr : BitVec 32) (errStk : Nat) (P Q : SepProp)
    (hVenErr : pl.veneerAt libc_callocAtom.id 152 = none)
    (hErr : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr
      { stackNeed := errStk, pre := fun _ => P,
        post := fun _ rb' => ⌜rb'.x0 = errPtr⌝ ∗ ptsTo errPtr .full (leBytes32 oldErr) ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr libc_callocAtom.id)
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxErr)
      (libcCallocOverflowSpec m n errPtr errStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [libcCallocOverflowSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = m ∧ rb0.x1 = n ∧ n ≠ 0#64 ∧ 2 ^ 64 ≤ m.toNat * n.toNat⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hnNe, hovf⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0] at hovf
  rw [← hx1] at hnNe hovf
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_cp (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hnB : (rb0.x1 == 0#64) = false := beq_false_of_ne hnNe
  have humulNe : (BitVec.truncate 64 ((BitVec.zeroExtend 128 rb0.x0 * BitVec.zeroExtend 128 rb0.x1) >>> 64) == 0#64) = false :=
    beq_false_of_ne (umulh_shr_ne_zero_of_ge rb0.x0 rb0.x1 hovf)
  sym_steps
  sym_call hErr
  refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = errPtr⌝ ∗ _) (by sep_perm)
    (Reaches.pure_left fun he => ?_)
  rw [he]
  have hle : (leBytes32 oldErr).length = 4 := leBytes32_len_cp _
  sym_steps
  sym_stack_free
  sym_ret

private theorem libc_calloc_oom_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMal : SepProp} [SepPersistent ctxMal]
    (m n : BitVec 64) (malStk : Nat) (P Q : SepProp)
    (hVenMal : pl.veneerAt libc_callocAtom.id 32 = none)
    (hMal : AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr libc_callocAtom.id)
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal)
      (libcCallocOomSpec m n malStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [libcCallocOomSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = m ∧ rb0.x1 = n ∧ m.toNat * n.toNat < 2 ^ 64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hnoOvf⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0, ← hx1] at hMal hnoOvf
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_cp (rb0.sp - 48#64)) Entails.rfl)) ?_
  by_cases hn0 : rb0.x1 = 0#64
  · have hnB : (rb0.x1 == 0#64) = true := by rw [hn0]; rfl
    sym_steps
    sym_call hMal
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hp0 => ?_)
    rw [hp0]
    sym_steps
    sym_stack_free
    sym_ret
  · have hnB : (rb0.x1 == 0#64) = false := beq_false_of_ne hn0
    have humul0 := umulh_shr_eq_zero_of_lt rb0.x0 rb0.x1 hnoOvf
    sym_steps
    rw [humul0]
    sym_steps
    sym_call hMal
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hp0 => ?_)
    rw [hp0]
    sym_steps
    sym_stack_free
    sym_ret

private theorem libc_calloc_allzero_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMal ctxAz : SepProp} [SepPersistent ctxMal] [SepPersistent ctxAz]
    (m n p : BitVec 64) (azRet : BitVec 32) (dqRep : Dfrac) (malStk azStk : Nat)
    (P M Q : SepProp)
    (hAzNe : azRet ≠ 0#32)
    (hDefAz : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hVenMal : pl.veneerAt libc_callocAtom.id 32 = none)
    (hVenAz : pl.veneerAt libc_callocAtom.id 172 = none)
    (hMal : AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ M })
    (hAz : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctxAz
      { stackNeed := azStk, pre := fun rb => ⌜rb.x0 = p⌝ ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = azRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr libc_callocAtom.id)
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal ∗ ctxAz)
      (libcCallocAllzeroSpec pl m n p dqRep malStk azStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [libcCallocAllzeroSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = m ∧ rb0.x1 = n ∧ m.toNat * n.toNat < 2 ^ 64 ∧ p ≠ 0#64⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hnoOvf, hpNe⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0, ← hx1] at hMal hnoOvf
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_cp (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hcont : ∀ (rb : MachineRegs),
      rb.x0 = rb0.x1 * rb0.x0 → rb.x19 = rb0.x1 * rb0.x0 →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr libc_callocAtom.id + 32#64)
        (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal ∗ ctxAz ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsToUninit (rb0.sp - 48#64 + 32#64) 16 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = p⌝ ∗ ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ Q) := by
    intro rb h0 h19 h29 hsprb hcs
    have hrb : rb = { rb with x0 := rb0.x1 * rb0.x0, x19 := rb0.x1 * rb0.x0,
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at h0 h19 h29 hsprb; subst h0 h19 h29 hsprb; rfl
    rw [hrb]
    sym_call hMal
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = p⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hp => ?_)
    rw [hp]
    have hpB : (p == 0#64) = false := beq_false_of_ne hpNe
    have hlenRep : (leBytes32 0#32).length = 4 := leBytes32_len_cp _
    sym_steps
    sym_call hAz
    refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = azRet⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun haz => ?_)
    have hazNe : (BitVec.truncate 32 rb_ret.x0 == 0#32) = false := by
      rw [haz]; exact beq_false_of_ne hAzNe
    sym_branch
    sym_steps
    sym_stack_free
    sym_ret
  by_cases hn0 : rb0.x1 = 0#64
  · have hnB : (rb0.x1 == 0#64) = true := by rw [hn0]; rfl
    sym_steps
    refine Reaches.mono_pre (by sep_cancel) (hcont _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl }
  · have hnB : (rb0.x1 == 0#64) = false := beq_false_of_ne hn0
    have humul0 := umulh_shr_eq_zero_of_lt rb0.x0 rb0.x1 hnoOvf
    sym_steps
    rw [humul0]
    sym_steps
    refine Reaches.mono_pre (by sep_cancel) (hcont _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem libc_calloc_small_memset_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMal ctxAz ctxMem : SepProp}
    [SepPersistent ctxMal] [SepPersistent ctxAz] [SepPersistent ctxMem]
    (m n p : BitVec 64) (dqRep : Dfrac) (malStk azStk memStk : Nat)
    (P M1 M2 Q : SepProp)
    (hDefAz : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hVenMal : pl.veneerAt libc_callocAtom.id 32 = none)
    (hVenAz : pl.veneerAt libc_callocAtom.id 172 = none)
    (hVenMem : pl.veneerAt libc_callocAtom.id 220 = none)
    (hMal : AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ M1 })
    (hAz : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctxAz
      { stackNeed := azStk, pre := fun rb => ⌜rb.x0 = p⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ M2 })
    (hMem : AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = p ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = n * m⌝ ∗ M2,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ Q }) :
    AbiCallOk onExit (pl.atomAddr libc_callocAtom.id)
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal ∗ ctxAz ∗ ctxMem)
      (libcCallocSmallMemsetSpec pl m n p dqRep malStk azStk memStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [libcCallocSmallMemsetSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = m ∧ rb0.x1 = n ∧ m.toNat * n.toNat < 2 ^ 64 ∧ p ≠ 0#64 ∧ (n * m).toNat ≤ 0xfff⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hnoOvf, hpNe, hSmall⟩ => ?_)
  have hcap48 : 48 ≤ cap := by omega
  sym_stack_alloc 48
  rw [← hx0, ← hx1] at hMal hMem hnoOvf hSmall
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 48#64) 16 ∗ ptsToUninit (rb0.sp - 48#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 48#64 + 32#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_48_cp (rb0.sp - 48#64)) Entails.rfl)) ?_
  have hcont : ∀ (rb : MachineRegs),
      rb.x0 = rb0.x1 * rb0.x0 → rb.x19 = rb0.x1 * rb0.x0 →
      rb.x29 = rb0.sp - 48#64 → rb.sp = rb0.sp - 48#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr libc_callocAtom.id + 32#64)
        (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal ∗ ctxAz ∗ ctxMem ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 48#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 48#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsToUninit (rb0.sp - 48#64 + 32#64) 16 ∗
         StackBelow (rb0.sp - 48#64) (cap - 48) ∗
         ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ P)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = p⌝ ∗ ptsTo (pl.symAddr "__malloc_replaced") dqRep (leBytes32 0#32) ∗ Q) := by
    intro rb h0 h19 h29 hsprb hcs
    have hrb : rb = { rb with x0 := rb0.x1 * rb0.x0, x19 := rb0.x1 * rb0.x0,
                              x29 := rb0.sp - 48#64, sp := rb0.sp - 48#64 } := by
      cases rb; dsimp only at h0 h19 h29 hsprb; subst h0 h19 h29 hsprb; rfl
    rw [hrb]
    sym_call hMal
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = p⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hp => ?_)
    rw [hp]
    have hpB : (p == 0#64) = false := beq_false_of_ne hpNe
    have hlenRep : (leBytes32 0#32).length = 4 := leBytes32_len_cp _
    sym_steps
    sym_call hAz
    refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun haz => ?_)
    have hazEq : (BitVec.truncate 32 rb_ret.x0 == 0#32) = true := by rw [haz]; rfl
    sym_branch
    sym_steps
    have hls : (rb0.x1 * rb0.x0 ≤ 0xfff#64) := by
      simp only [BitVec.le_def, BitVec.toNat_ofNat]; exact hSmall
    have hlsB : decide (rb0.x1 * rb0.x0 ≤ 0xfff#64) = true := decide_eq_true hls
    sym_branch
    sym_steps
    sym_stack_free
    sym_call hMem
  by_cases hn0 : rb0.x1 = 0#64
  · have hnB : (rb0.x1 == 0#64) = true := by rw [hn0]; rfl
    sym_steps
    refine Reaches.mono_pre (by sep_cancel) (hcont _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl }
  · have hnB : (rb0.x1 == 0#64) = false := beq_false_of_ne hn0
    have humul0 := umulh_shr_eq_zero_of_lt rb0.x0 rb0.x1 hnoOvf
    sym_steps
    rw [humul0]
    sym_steps
    refine Reaches.mono_pre (by sep_cancel) (hcont _ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x29_eq := rfl, sp_eq := rfl }

/-! ## 5. Public Interface -/

public section

/-- Persistent code context for `__procfdname` and `__libc_calloc`. -/
@[expose] def stdioCallocProcfdCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded procfdnameAtom pl ∗
  CodeAtomLoaded libc_callocAtom pl

instance instSepPersistentStdioCallocProcfdCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioCallocProcfdCodeCtx pl) := by
  unfold stdioCallocProcfdCodeCtx; infer_instance

/-- Placement conditions for `__procfdname` and `__libc_calloc`. -/
@[expose] def StdioCallocProcfdPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "__procfdname" = pl.atomAddr procfdnameAtom.id ∧
  pl.symAddr "__libc_calloc" = pl.atomAddr libc_callocAtom.id ∧
  pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false ∧
  pl.veneerAt libc_callocAtom.id 32 = none ∧
  pl.veneerAt libc_callocAtom.id 152 = none ∧
  pl.veneerAt libc_callocAtom.id 172 = none ∧
  pl.veneerAt libc_callocAtom.id 220 = none

/-- Existential interface bundle for `__procfdname` and `__libc_calloc`. -/
structure StdioCallocProcfdIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  procfdname_zero_ok : ∀ buf b0 b8 b12 b14,
    AbiCallOk onExit (pl.symAddr "__procfdname") Ctx (procfdnameZeroSpec buf b0 b8 b12 b14)
  libc_calloc_overflow_ok : ∀ {ctxErr : SepProp} [SepPersistent ctxErr]
      (m n errPtr : BitVec 64) (oldErr : BitVec 32) (errStk : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr
      { stackNeed := errStk, pre := fun _ => P,
        post := fun _ rb' => ⌜rb'.x0 = errPtr⌝ ∗ ptsTo errPtr .full (leBytes32 oldErr) ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__libc_calloc") (Ctx ∗ ctxErr)
      (libcCallocOverflowSpec m n errPtr errStk P Q)
  libc_calloc_oom_ok : ∀ {ctxMal : SepProp} [SepPersistent ctxMal]
      (m n : BitVec 64) (malStk : Nat) (P Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__libc_calloc") (Ctx ∗ ctxMal)
      (libcCallocOomSpec m n malStk P Q)
  libc_calloc_allzero_ok : ∀ {ctxMal ctxAz : SepProp} [SepPersistent ctxMal] [SepPersistent ctxAz]
      (m n p : BitVec 64) (azRet : BitVec 32) (dqRep : Dfrac) (malStk azStk : Nat)
      (P M Q : SepProp),
    azRet ≠ 0#32 →
    AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ M } →
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctxAz
      { stackNeed := azStk, pre := fun rb => ⌜rb.x0 = p⌝ ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = azRet⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__libc_calloc") (Ctx ∗ ctxMal ∗ ctxAz)
      (libcCallocAllzeroSpec pl m n p dqRep malStk azStk P Q)
  libc_calloc_small_memset_ok : ∀ {ctxMal ctxAz ctxMem : SepProp}
      [SepPersistent ctxMal] [SepPersistent ctxAz] [SepPersistent ctxMem]
      (m n p : BitVec 64) (dqRep : Dfrac) (malStk azStk memStk : Nat)
      (P M1 M2 Q : SepProp),
    AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ M1 } →
    AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctxAz
      { stackNeed := azStk, pre := fun rb => ⌜rb.x0 = p⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ M2 } →
    AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = p ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = n * m⌝ ∗ M2,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ Q } →
    AbiCallOk onExit (pl.symAddr "__libc_calloc") (Ctx ∗ ctxMal ∗ ctxAz ∗ ctxMem)
      (libcCallocSmallMemsetSpec pl m n p dqRep malStk azStk memStk P Q)

attribute [instance] StdioCallocProcfdIface.isPers

/-- Build `StdioCallocProcfdIface` from `StdioCallocProcfdPlacement`. -/
def mkStdioCallocProcfdIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioCallocProcfdPlacement pl) : StdioCallocProcfdIface onExit pl where
  Ctx := stdioCallocProcfdCodeCtx pl
  procfdname_zero_ok buf b0 b8 b12 b14 := by
    rw [hPl.1]
    exact AbiCallOk.mono_ctx (by unfold stdioCallocProcfdCodeCtx; sep_cancel)
      (procfdname_zero_atom_ok onExit pl buf b0 b8 b12 b14)
  libc_calloc_overflow_ok m n errPtr oldErr errStk P Q hErr := by
    obtain ⟨_, hCc, _, _, hvErr, _, _⟩ := hPl; rw [hCc]
    exact AbiCallOk.mono_ctx (by unfold stdioCallocProcfdCodeCtx; sep_cancel)
      (libc_calloc_overflow_atom_ok onExit pl m n errPtr oldErr errStk P Q hvErr hErr)
  libc_calloc_oom_ok m n malStk P Q hMal := by
    obtain ⟨_, hCc, _, hvMal, _, _, _⟩ := hPl; rw [hCc]
    exact AbiCallOk.mono_ctx (by unfold stdioCallocProcfdCodeCtx; sep_cancel)
      (libc_calloc_oom_atom_ok onExit pl m n malStk P Q hvMal hMal)
  libc_calloc_allzero_ok m n p azRet dqRep malStk azStk P M Q hAzNe hMal hAz := by
    obtain ⟨_, hCc, hDefAz, hvMal, _, hvAz, _⟩ := hPl; rw [hCc]
    exact AbiCallOk.mono_ctx (by unfold stdioCallocProcfdCodeCtx; sep_cancel)
      (libc_calloc_allzero_atom_ok onExit pl m n p azRet dqRep malStk azStk P M Q hAzNe hDefAz hvMal hvAz hMal hAz)
  libc_calloc_small_memset_ok m n p dqRep malStk azStk memStk P M1 M2 Q hMal hAz hMem := by
    obtain ⟨_, hCc, hDefAz, hvMal, _, hvAz, hvMem⟩ := hPl; rw [hCc]
    exact AbiCallOk.mono_ctx (by unfold stdioCallocProcfdCodeCtx; sep_cancel)
      (libc_calloc_small_memset_atom_ok onExit pl m n p dqRep malStk azStk memStk P M1 M2 Q hDefAz hvMal hvAz hvMem hMal hAz hMem)

@[fn_spec "__procfdname"]
theorem procfdname_zero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (buf : BitVec 64) (b0 b8 b12 b14 : List (BitVec 8))
    (hsym : pl.symAddr "__procfdname" = pl.atomAddr procfdnameAtom.id) :
    AbiCallOk onExit (pl.symAddr "__procfdname")
      (CodeAtomLoaded procfdnameAtom pl) (procfdnameZeroSpec buf b0 b8 b12 b14) := by
  rw [hsym]; exact procfdname_zero_atom_ok onExit pl buf b0 b8 b12 b14

@[fn_spec "__libc_calloc"]
theorem libc_calloc_overflow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxErr : SepProp} [SepPersistent ctxErr]
    (m n errPtr : BitVec 64) (oldErr : BitVec 32) (errStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "__libc_calloc" = pl.atomAddr libc_callocAtom.id)
    (hvErr : pl.veneerAt libc_callocAtom.id 152 = none)
    (hErr : AbiCallOk onExit (pl.symAddr "___errno_location") ctxErr
      { stackNeed := errStk, pre := fun _ => P,
        post := fun _ rb' => ⌜rb'.x0 = errPtr⌝ ∗ ptsTo errPtr .full (leBytes32 oldErr) ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__libc_calloc")
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxErr)
      (libcCallocOverflowSpec m n errPtr errStk P Q) := by
  rw [hsym]; exact libc_calloc_overflow_atom_ok onExit pl m n errPtr oldErr errStk P Q hvErr hErr

@[fn_spec "__libc_calloc"]
theorem libc_calloc_oom_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMal : SepProp} [SepPersistent ctxMal]
    (m n : BitVec 64) (malStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "__libc_calloc" = pl.atomAddr libc_callocAtom.id)
    (hvMal : pl.veneerAt libc_callocAtom.id 32 = none)
    (hMal : AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__libc_calloc")
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal)
      (libcCallocOomSpec m n malStk P Q) := by
  rw [hsym]; exact libc_calloc_oom_atom_ok onExit pl m n malStk P Q hvMal hMal

@[fn_spec "__libc_calloc"]
theorem libc_calloc_allzero_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMal ctxAz : SepProp} [SepPersistent ctxMal] [SepPersistent ctxAz]
    (m n p : BitVec 64) (azRet : BitVec 32) (dqRep : Dfrac) (malStk azStk : Nat)
    (P M Q : SepProp) (hAzNe : azRet ≠ 0#32)
    (hsym : pl.symAddr "__libc_calloc" = pl.atomAddr libc_callocAtom.id)
    (hDefAz : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hvMal : pl.veneerAt libc_callocAtom.id 32 = none)
    (hvAz : pl.veneerAt libc_callocAtom.id 172 = none)
    (hMal : AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ M })
    (hAz : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctxAz
      { stackNeed := azStk, pre := fun rb => ⌜rb.x0 = p⌝ ∗ M,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = azRet⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__libc_calloc")
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal ∗ ctxAz)
      (libcCallocAllzeroSpec pl m n p dqRep malStk azStk P Q) := by
  rw [hsym]
  exact libc_calloc_allzero_atom_ok onExit pl m n p azRet dqRep malStk azStk P M Q hAzNe hDefAz hvMal hvAz hMal hAz

@[fn_spec "__libc_calloc"]
theorem libc_calloc_small_memset_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMal ctxAz ctxMem : SepProp}
    [SepPersistent ctxMal] [SepPersistent ctxAz] [SepPersistent ctxMem]
    (m n p : BitVec 64) (dqRep : Dfrac) (malStk azStk memStk : Nat)
    (P M1 M2 Q : SepProp)
    (hsym : pl.symAddr "__libc_calloc" = pl.atomAddr libc_callocAtom.id)
    (hDefAz : pl.isUndefWeakTarget (.sym "__malloc_allzerop" true) = false)
    (hvMal : pl.veneerAt libc_callocAtom.id 32 = none)
    (hvAz : pl.veneerAt libc_callocAtom.id 172 = none)
    (hvMem : pl.veneerAt libc_callocAtom.id 220 = none)
    (hMal : AbiCallOk onExit (pl.symAddr "__libc_malloc") ctxMal
      { stackNeed := malStk, pre := fun rb => ⌜rb.x0 = n * m⌝ ∗ P,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ M1 })
    (hAz : AbiCallOk onExit (pl.symAddr "__malloc_allzerop") ctxAz
      { stackNeed := azStk, pre := fun rb => ⌜rb.x0 = p⌝ ∗ M1,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗ M2 })
    (hMem : AbiCallOk onExit (pl.symAddr "memset") ctxMem
      { stackNeed := memStk,
        pre := fun rb => ⌜rb.x0 = p ∧ BitVec.truncate 32 rb.x1 = 0#32 ∧ rb.x2 = n * m⌝ ∗ M2,
        post := fun _ rb' => ⌜rb'.x0 = p⌝ ∗ Q }) :
    AbiCallOk onExit (pl.symAddr "__libc_calloc")
      (CodeAtomLoaded libc_callocAtom pl ∗ ctxMal ∗ ctxAz ∗ ctxMem)
      (libcCallocSmallMemsetSpec pl m n p dqRep malStk azStk memStk P Q) := by
  rw [hsym]
  exact libc_calloc_small_memset_atom_ok onExit pl m n p dqRep malStk azStk memStk P M1 M2 Q hDefAz hvMal hvAz hvMem hMal hAz hMem

end

end VerifiedLibraries.MuslRust
