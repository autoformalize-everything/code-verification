/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Stdio.FileInv
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
public import VerifiedLibraries.MuslRust.Proofs.Contracts

import VerifiedLibraries.MuslRust.Proofs.Leaves.SyscallRet
import VerifiedLibraries.MuslRust.Proofs.Leaves.ErrnoLocation

set_option autoImplicit false

/-!
# Musl `fread` Machine Proof

Placement-generic AtomSep specifications and proofs for `fread(dest, size, nmemb, f)` (69 insns, 80B stack):
- `freadLoopStep`: arbitrary chunked reads via `__toread` + `f->read` (0 or more non-empty chunks, terminating on full fill, `__toread` failure, or `f->read = 0` EOF)
- `freadUnlockedSpec`: unlocked stream (`f->lock < 0`), optional buffered prefix (`rpos ≠ rend` via `memcpy`) + chunked `f->read` loop
- `freadLockedSpec`: lockable stream (`f->lock ≥ 0`), calling `__lockfile`, optional buffered prefix + chunked `f->read` loop, and `__unlockfile` if acquired
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure

namespace VerifiedLibraries.MuslRust

/-! ## 1. Pure Chunked-Read Outcome & Public Specifications -/

public section

/-- How a chunked `fread` loop terminates after reading a list of non-empty chunks. -/
inductive FreadStop where
  | full
  | toreadFail (trRet : BitVec 32)
  | readZero
  deriving DecidableEq

/-- `fread(dest, size, nmemb, f)` when `f->lock < 0` (unlocked), `rpos = rend` (no buffered prefix),
    and the read loop yields chunks `chunks` ending in `stop`. -/
@[expose] def freadUnlockedUnbufSpec (dest size nmemb f rpos : BitVec 64) (mode lock : BitVec 32)
    (dqLock : Dfrac) (chunks : List (List (BitVec 8))) (stop : FreadStop)
    (trStk rdStk : Nat) (P Q : SepProp) : AbiSpec :=
  let total := size * nmemb
  let readBytes := (chunks.map List.length).sum
  let retNmemb := if size = 0#64 then 0#64
                  else if BitVec.ofNat 64 readBytes = total then nmemb
                  else BitVec.ofNat 64 readBytes / size
  { stackNeed := 80 + max trStk rdStk,
    pre := fun rb =>
      ⌜rb.x0 = dest ∧ rb.x1 = size ∧ rb.x2 = nmemb ∧ rb.x3 = f ∧
        lock.toInt < 0 ∧ readBytes ≤ total.toNat ∧
        (stop = .full → readBytes = total.toNat) ∧
        (stop ≠ .full → readBytes < total.toNat) ∧
        (∀ c ∈ chunks, 0 < c.length)⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rpos) ∗
      ptsTo (f + 0x88#64) .full (leBytes32 mode) ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = retNmemb⌝ ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ Q }

/-- `fread(dest, size, nmemb, f)` when `f->lock < 0` (unlocked) and `rpos ≠ rend` (pre-buffered
    prefix of length `k = min(rend - rpos, size * nmemb)` copied via `memcpy`), followed by the
    unbuffered `__toread` + `f->read` loop over `chunks` ending in `stop`. -/
@[expose] def freadUnlockedBufSpec (dest size nmemb f rpos rend : BitVec 64) (mode lock : BitVec 32)
    (dqLock : Dfrac) (chunks : List (List (BitVec 8))) (stop : FreadStop)
    (mcStk trStk rdStk : Nat) (P Q : SepProp) : AbiSpec :=
  let total := size * nmemb
  let k := if rend - rpos ≤ total then rend - rpos else total
  let rem := total - k
  let readBytes := k.toNat + (chunks.map List.length).sum
  let retNmemb := if size = 0#64 then 0#64
                  else if BitVec.ofNat 64 readBytes = total then nmemb
                  else BitVec.ofNat 64 readBytes / size
  { stackNeed := 80 + max mcStk (max trStk rdStk),
    pre := fun rb =>
      ⌜rb.x0 = dest ∧ rb.x1 = size ∧ rb.x2 = nmemb ∧ rb.x3 = f ∧
        lock.toInt < 0 ∧ rpos ≠ rend ∧
        (chunks.map List.length).sum ≤ rem.toNat ∧
        (stop = .full → (chunks.map List.length).sum = rem.toNat) ∧
        (stop ≠ .full → (chunks.map List.length).sum < rem.toNat) ∧
        (∀ c ∈ chunks, 0 < c.length)⌝ ∗
      ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ∗
      ptsTo (f + 0x88#64) .full (leBytes32 mode) ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ P,
    post := fun _ rb' =>
      ⌜rb'.x0 = retNmemb⌝ ∗
      ptsTo (f + 0x8c#64) dqLock (leBytes32 lock) ∗ Q }

/-- `fread(dest, size, nmemb, f)` when `f->lock ≥ 0`, `rpos = rend` (no buffered prefix),
    acquiring `__lockfile` and releasing `__unlockfile` if acquired. -/
@[expose] def freadLockedUnbufSpec (dest size nmemb f : BitVec 64) (lock : BitVec 32)
    (chunks : List (List (BitVec 8))) (stop : FreadStop)
    (lkStk trStk rdStk ulkStk : Nat) (P Q : SepProp) : AbiSpec :=
  let total := size * nmemb
  let readBytes := (chunks.map List.length).sum
  let retNmemb := if size = 0#64 then 0#64
                  else if BitVec.ofNat 64 readBytes = total then nmemb
                  else BitVec.ofNat 64 readBytes / size
  { stackNeed := 80 + max (max lkStk ulkStk) (max trStk rdStk),
    pre := fun rb =>
      ⌜rb.x0 = dest ∧ rb.x1 = size ∧ rb.x2 = nmemb ∧ rb.x3 = f ∧
        0 ≤ lock.toInt ∧ readBytes ≤ total.toNat ∧
        (stop = .full → readBytes = total.toNat) ∧
        (stop ≠ .full → readBytes < total.toNat) ∧
        (∀ c ∈ chunks, 0 < c.length)⌝ ∗
      ptsTo (f + 0x8c#64) .full (leBytes32 lock) ∗ P,
    post := fun _ rb' => ⌜rb'.x0 = retNmemb⌝ ∗ Q }

/-- Inductive step predicate for the `fread` `__toread` + `f->read` loop over `chunks` ending in `stop`. -/
def FreadLoopSteps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctxTr ctxRd : SepProp) [SepPersistent ctxTr] [SepPersistent ctxRd]
    (f : BitVec 64) (trStk rdStk : Nat) :
    BitVec 64 → BitVec 64 → List (List (BitVec 8)) → FreadStop → SepProp → SepProp → Prop
  | _, rem, [], .full, P, Q => rem = 0#64 ∧ (P ⊢ Q)
  | _, rem, [], .toreadFail trRet, P, Q =>
      rem ≠ 0#64 ∧ trRet ≠ 0#32 ∧
      AbiCallOk onExit (pl.symAddr "__toread") ctxTr
        { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = trRet⌝ ∗ Q }
  | dst, rem, [], .readZero, P, Q =>
      rem ≠ 0#64 ∧ ∃ (readFn : BitVec 64) (dqR : Dfrac) (M : SepProp),
      AbiCallOk onExit (pl.symAddr "__toread") ctxTr
        { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
            ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M } ∧
      AbiCallOk onExit readFn ctxRd
        { stackNeed := rdStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = dst ∧ rb.x2 = rem⌝ ∗
            ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M,
          post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q }
  | dst, rem, c :: cs, stop, P, Q =>
      0 < c.length ∧ c.length ≤ rem.toNat ∧
      ∃ (readFn : BitVec 64) (dqR : Dfrac) (M1 M2 : SepProp),
      AbiCallOk onExit (pl.symAddr "__toread") ctxTr
        { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
          post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
            ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M1 } ∧
      AbiCallOk onExit readFn ctxRd
        { stackNeed := rdStk,
          pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = dst ∧ rb.x2 = rem⌝ ∗
            ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M1,
          post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 c.length⌝ ∗ M2 } ∧
      FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk
        (dst + BitVec.ofNat 64 c.length) (rem - BitVec.ofNat 64 c.length) cs stop M2 Q

theorem FreadLoopSteps.done {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    {f : BitVec 64} {trStk rdStk : Nat} {dst rem : BitVec 64} {P Q : SepProp}
    (hrem : rem = 0#64) (hPQ : P ⊢ Q) :
    FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem [] .full P Q :=
  ⟨hrem, hPQ⟩

theorem FreadLoopSteps.toreadFail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    {f : BitVec 64} {trStk rdStk : Nat} {dst rem : BitVec 64} {trRet : BitVec 32} {P Q : SepProp}
    (hrem : rem ≠ 0#64) (htr : trRet ≠ 0#32)
    (hTr : AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = trRet⌝ ∗ Q }) :
    FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem [] (.toreadFail trRet) P Q :=
  ⟨hrem, htr, hTr⟩

theorem FreadLoopSteps.readZero {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    {f : BitVec 64} {trStk rdStk : Nat} {dst rem : BitVec 64} {P Q : SepProp}
    (hrem : rem ≠ 0#64) (readFn : BitVec 64) (dqR : Dfrac) (M : SepProp)
    (hTr : AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M })
    (hRd : AbiCallOk onExit readFn ctxRd
      { stackNeed := rdStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = dst ∧ rb.x2 = rem⌝ ∗
          ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M,
        post := fun _ rb' => ⌜rb'.x0 = 0#64⌝ ∗ Q }) :
    FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem [] .readZero P Q :=
  ⟨hrem, readFn, dqR, M, hTr, hRd⟩

theorem FreadLoopSteps.cons {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    {f : BitVec 64} {trStk rdStk : Nat} {dst rem : BitVec 64}
    {c : List (BitVec 8)} {cs : List (List (BitVec 8))} {stop : FreadStop} {P Q : SepProp}
    (hcPos : 0 < c.length) (hcLe : c.length ≤ rem.toNat)
    (readFn : BitVec 64) (dqR : Dfrac) (M1 M2 : SepProp)
    (hTr : AbiCallOk onExit (pl.symAddr "__toread") ctxTr
      { stackNeed := trStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ P,
        post := fun _ rb' => ⌜BitVec.truncate 32 rb'.x0 = 0#32⌝ ∗
          ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M1 })
    (hRd : AbiCallOk onExit readFn ctxRd
      { stackNeed := rdStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = dst ∧ rb.x2 = rem⌝ ∗
          ptsTo (f + 0x40#64) dqR (leBytes64 readFn) ∗ M1,
        post := fun _ rb' => ⌜rb'.x0 = BitVec.ofNat 64 c.length⌝ ∗ M2 })
    (hTail : FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk
      (dst + BitVec.ofNat 64 c.length) (rem - BitVec.ofNat 64 c.length) cs stop M2 Q) :
    FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem (c :: cs) stop P Q :=
  ⟨hcPos, hcLe, readFn, dqR, M1, M2, hTr, hRd, hTail⟩

theorem FreadLoopSteps.conseq {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    {f : BitVec 64} {trStk rdStk : Nat} {dst rem : BitVec 64}
    {chunks : List (List (BitVec 8))} {stop : FreadStop} {P P' Q Q' : SepProp}
    (hP : P' ⊢ P) (hQ : Q ⊢ Q')
    (h : FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem chunks stop P Q) :
    FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem chunks stop P' Q' := by
  induction chunks generalizing dst rem P P' Q Q' with
  | nil =>
    cases stop with
    | full => exact ⟨h.1, Entails.trans hP (Entails.trans h.2 hQ)⟩
    | toreadFail trRet =>
      refine ⟨h.1, h.2.1, ?_⟩
      refine AbiCallOk.conseq (by dsimp only; omega) ?_ ?_ h.2.2
      · intro _; exact sepConj_mono Entails.rfl hP
      · intro _ _; exact sepConj_mono Entails.rfl hQ
    | readZero =>
      rcases h with ⟨hrem, readFn, dqR, M, hTr, hRd⟩
      refine ⟨hrem, readFn, dqR, M, ?_, ?_⟩
      · refine AbiCallOk.conseq (by dsimp only; omega) ?_ ?_ hTr
        · intro _; exact sepConj_mono Entails.rfl hP
        · intro _ _; exact Entails.rfl
      · refine AbiCallOk.conseq (by dsimp only; omega) ?_ ?_ hRd
        · intro _; exact Entails.rfl
        · intro _ _; exact sepConj_mono Entails.rfl hQ
  | cons c cs ih =>
    rcases h with ⟨hcPos, hcLe, readFn, dqR, M1, M2, hTr, hRd, hTail⟩
    refine ⟨hcPos, hcLe, readFn, dqR, M1, M2, ?_, hRd, ih Entails.rfl hQ hTail⟩
    refine AbiCallOk.conseq (by dsimp only; omega) ?_ ?_ hTr
    · intro _; exact sepConj_mono Entails.rfl hP
    · intro _ _; exact Entails.rfl

theorem FreadLoopSteps.frame {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    {f : BitVec 64} {trStk rdStk : Nat} {dst rem : BitVec 64}
    {chunks : List (List (BitVec 8))} {stop : FreadStop} {P Q : SepProp} (F : SepProp)
    (h : FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem chunks stop P Q) :
    FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem chunks stop (P ∗ F) (Q ∗ F) := by
  induction chunks generalizing dst rem P Q with
  | nil =>
    cases stop with
    | full => exact ⟨h.1, sepConj_mono h.2 Entails.rfl⟩
    | toreadFail trRet =>
      exact ⟨h.1, h.2.1, AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega)
        (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
        (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm) (h.2.2.frame F)⟩
    | readZero =>
      rcases h with ⟨hrem, readFn, dqR, M, hTr, hRd⟩
      exact ⟨hrem, readFn, dqR, M ∗ F,
        AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega)
          (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
          (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm) (hTr.frame F),
        AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega)
          (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
          (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm) (hRd.frame F)⟩
  | cons c cs ih =>
    rcases h with ⟨hcPos, hcLe, readFn, dqR, M1, M2, hTr, hRd, hTail⟩
    exact ⟨hcPos, hcLe, readFn, dqR, M1 ∗ F, M2 ∗ F,
      AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega)
        (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
        (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm) (hTr.frame F),
      AbiCallOk.conseq (by dsimp only [AbiSpec.frame]; omega)
        (fun _ => by dsimp only [AbiSpec.frame]; sep_perm)
        (fun _ _ => by dsimp only [AbiSpec.frame]; sep_perm) (hRd.frame F),
      ih hTail⟩

end

/-! ## 2. Private Helpers -/

private theorem leBytes32_len_fr (v : BitVec 32) : (leBytes32 v).length = 4 := by
  simp [leBytes32]

private theorem leBytes64_len_fr (v : BitVec 64) : (leBytes64 v).length = 8 := by
  simp [leBytes64]

private theorem leBytes64_pair_len_fr (a b : BitVec 64) : (leBytes64 a ++ leBytes64 b).length = 16 := by
  simp [leBytes64]

private theorem split_ptsToUninit_80_fr (base : BitVec 64) :
    ptsToUninit base 80 ⊢
      ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
      ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
      ptsToUninit (base + 64#64) 16 := by
  have h1 := ptsToUninit_split base 16 64 (by decide)
  have h2 := ptsToUninit_split (base + 16#64) 16 48 (by decide)
  have h3 := ptsToUninit_split (base + 32#64) 16 32 (by decide)
  have h4 := ptsToUninit_split (base + 48#64) 16 16 (by decide)
  have ha1 : base + 16#64 + BitVec.ofNat 64 16 = base + 32#64 := by bv_omega
  have ha2 : base + 32#64 + BitVec.ofNat 64 16 = base + 48#64 := by bv_omega
  have ha3 : base + 48#64 + BitVec.ofNat 64 16 = base + 64#64 := by bv_omega
  rw [ha1] at h2; rw [ha2] at h3; rw [ha3] at h4
  have heq : ptsToUninit base 80 =
      (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
       ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
       ptsToUninit (base + 64#64) 16) :=
    calc ptsToUninit base 80 = ptsToUninit base (16 + 64) := rfl
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) (16 + 48)) := h1
      _ = (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ ptsToUninit (base + 32#64) (16 + 32))) := by rw [h2]
      _ = (ptsToUninit base 16 ∗ (ptsToUninit (base + 16#64) 16 ∗ (ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) (16 + 16)))) := by rw [h3]
      _ = (ptsToUninit base 16 ∗ ptsToUninit (base + 16#64) 16 ∗
           ptsToUninit (base + 32#64) 16 ∗ ptsToUninit (base + 48#64) 16 ∗
           ptsToUninit (base + 64#64) 16) := by rw [h4]
  rw [heq]; exact Entails.rfl

private theorem bit31_of_lt_zero_fr (v : BitVec 32) (hlt : v.toInt < 0) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = true := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_true hlt

private theorem bit31_of_ge_zero_fr (v : BitVec 32) (hge : 0 ≤ v.toInt) :
    (BitVec.zeroExtend 64 v).getLsbD 31 = false := by
  have hb : (BitVec.zeroExtend 64 v).getLsbD 31 = v.msb := by
    simp [BitVec.zeroExtend, BitVec.msb_eq_getLsbD_last]
  rw [hb, BitVec.msb_eq_toInt]; exact decide_eq_false (by omega)

private theorem mov_w_trunc32_fr (v : BitVec 64) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 v))) =
      BitVec.zeroExtend 64 (BitVec.truncate 32 v) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [BitVec.truncate, BitVec.zeroExtend, hi]

private theorem trunc32_mode_step_fr (m : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 (m - BitVec.truncate 32 1#64) ||| BitVec.zeroExtend 64 m) =
      (m - 1#32) ||| m := by
  have h1 : BitVec.truncate 32 1#64 = 1#32 := by decide
  rw [h1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hi64 : i < 64 := by omega
  simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    hi, hi64, decide_true, Bool.true_and]

private theorem udiv_zero_eq_fr (a : BitVec 64) : a / 0#64 = 0#64 := by
  simp

private theorem bv_sub_ne_self_fr (T rem : BitVec 64) (h : rem ≠ 0#64) : T - rem ≠ T := by
  bv_omega

private theorem bv_sub_sub_add_fr (T rem C S : BitVec 64) : T - (rem - C) + S = T - rem + (C + S) := by
  bv_omega

/-! ## 3. Machine-Code Proofs -/

private theorem fread_exit_full_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxUlk : SepProp} [SepPersistent ctxUlk]
    (rb0 : MachineRegs) (cap : Nat) (f size nmemb : BitVec 64) (lkRet : BitVec 32)
    (ulkStk : Nat) (Q1 Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 80 ≤ rb0.sp.toNat) (hcap : 80 + ulkStk ≤ cap)
    (hVenUlk : pl.veneerAt freadAtom.id 268 = none)
    (hUlk : if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ Q1, post := fun _ _ => Q }
      else (Q1 ⊢ Q)) :
    ∀ (rb : MachineRegs),
      rb.x20 = f →
      rb.x22 = (if size = 0#64 then 0#64 else nmemb) →
      rb.x25 = BitVec.zeroExtend 64 lkRet →
      rb.x29 = rb0.sp - 80#64 → rb.sp = rb0.sp - 80#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                                      x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr freadAtom.id + 260#64)
        (CodeAtomLoaded freadAtom pl ∗ ctxUlk ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
         ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
         ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
         StackBelow (rb0.sp - 80#64) (cap - 80) ∗ Q1)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = (if size = 0#64 then 0#64 else nmemb)⌝ ∗ Q) := by
  intro rb h20 h22 h25 h29 hsprb hcs
  have hcap80 : 80 ≤ cap := by omega
  have hrb : rb = { rb with x20 := f, x22 := (if size = 0#64 then 0#64 else nmemb),
                            x25 := BitVec.zeroExtend 64 lkRet,
                            x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } := by
    cases rb; dsimp only at h20 h22 h25 h29 hsprb; subst h20 h22 h25 h29 hsprb; rfl
  rw [hrb]
  by_cases hlk0 : lkRet = 0#32
  · subst hlk0
    rw [ite_eq_right_of_eq_false (h := eq_false (by decide))] at hUlk
    sym_steps
    refine Reaches.mono_pre (P' := Q ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hUlk Entails.rfl)) ?_
    sym_stack_free
    sym_ret
  · rw [ite_eq_left_of_eq_true (h := eq_true hlk0)] at hUlk
    have hne : (lkRet == 0#32) = false := beq_false_of_ne hlk0
    sym_branch
    sym_steps
    sym_call hUlk
    sym_steps
    sym_stack_free
    sym_ret

private theorem fread_exit_short_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxUlk : SepProp} [SepPersistent ctxUlk]
    (rb0 : MachineRegs) (cap : Nat) (f size total rem : BitVec 64) (lkRet : BitVec 32)
    (ulkStk : Nat) (Q1 Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 80 ≤ rb0.sp.toNat) (hcap : 80 + ulkStk ≤ cap)
    (hVenUlk : pl.veneerAt freadAtom.id 160 = none)
    (hUlk : if lkRet ≠ 0#32 then
        AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
          { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ Q1, post := fun _ _ => Q }
      else (Q1 ⊢ Q)) :
    ∀ (rb : MachineRegs),
      rb.x19 = rem → rb.x20 = f → rb.x23 = size → rb.x24 = total →
      rb.x25 = BitVec.zeroExtend 64 lkRet →
      rb.x29 = rb0.sp - 80#64 → rb.sp = rb0.sp - 80#64 →
      CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                      x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                                      x29 := rb.x29, sp := rb.sp } rb →
      Reaches onExit (pl.atomAddr freadAtom.id + 220#64)
        (CodeAtomLoaded freadAtom pl ∗ ctxUlk ∗ regsOwn rb ∗
         ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
         ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
         ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
         ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
         ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
         StackBelow (rb0.sp - 80#64) (cap - 80) ∗ Q1)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
          ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
          ⌜rb'.x0 = (total - rem) / size⌝ ∗ Q) := by
  intro rb h19 h20 h23 h24 h25 h29 hsprb hcs
  have hcap80 : 80 ≤ cap := by omega
  have hrb : rb = { rb with x19 := rem, x20 := f, x23 := size, x24 := total,
                            x25 := BitVec.zeroExtend 64 lkRet,
                            x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } := by
    cases rb; dsimp only at h19 h20 h23 h24 h25 h29 hsprb; subst h19 h20 h23 h24 h25 h29 hsprb; rfl
  rw [hrb]
  by_cases hlk0 : lkRet = 0#32
  · subst hlk0
    rw [ite_eq_right_of_eq_false (h := eq_false (by decide))] at hUlk
    sym_steps
    refine Reaches.mono_pre (P' := Q ∗ _)
      (Entails.trans (by sep_perm) (sepConj_mono hUlk Entails.rfl)) ?_
    sym_stack_free
    sym_ret
    · intro h; subst h; simp
  · rw [ite_eq_left_of_eq_true (h := eq_true hlk0)] at hUlk
    have hne : (lkRet != 0#32) = true := by simp [hlk0]
    sym_branch
    sym_steps
    sym_call hUlk
    sym_steps
    sym_stack_free
    sym_ret
    · intro h; subst h; simp

private theorem fread_loop_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTr ctxRd ctxUlk : SepProp}
    [SepPersistent ctxTr] [SepPersistent ctxRd] [SepPersistent ctxUlk]
    (rb0 : MachineRegs) (cap : Nat) (f size nmemb : BitVec 64) (lkRet : BitVec 32)
    (trStk rdStk ulkStk : Nat) (Q : SepProp)
    (hsp : rb0.sp.toNat % 16 = 0) (hspb : 80 ≤ rb0.sp.toNat)
    (hcap : 80 + max ulkStk (max trStk rdStk) ≤ cap)
    (hVenTr : pl.veneerAt freadAtom.id 184 = none)
    (hVenUlk1 : pl.veneerAt freadAtom.id 160 = none)
    (hVenUlk2 : pl.veneerAt freadAtom.id 268 = none) :
    ∀ (chunks : List (List (BitVec 8))) (stop : FreadStop)
      (dst rem : BitVec 64) (P Q1 : SepProp),
      FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dst rem chunks stop P Q1 →
      (if lkRet ≠ 0#32 then
          AbiCallOk onExit (pl.symAddr "__unlockfile") ctxUlk
            { stackNeed := ulkStk, pre := fun rb => ⌜rb.x0 = f⌝ ∗ Q1, post := fun _ _ => Q }
        else (Q1 ⊢ Q)) →
      (chunks.map List.length).sum ≤ rem.toNat →
      (stop = .full → (chunks.map List.length).sum = rem.toNat) →
      (stop ≠ .full → (chunks.map List.length).sum < rem.toNat) →
      ∀ (rb : MachineRegs),
        rb.x19 = rem → rb.x20 = f → rb.x21 = dst →
        rb.x22 = (if size = 0#64 then 0#64 else nmemb) →
        rb.x23 = size → rb.x24 = size * nmemb →
        rb.x25 = BitVec.zeroExtend 64 lkRet →
        rb.x29 = rb0.sp - 80#64 → rb.sp = rb0.sp - 80#64 →
        CalleeSavedPreserved { rb0 with x19 := rb.x19, x20 := rb.x20, x21 := rb.x21, x22 := rb.x22,
                                        x23 := rb.x23, x24 := rb.x24, x25 := rb.x25, x26 := rb.x26,
                                        x29 := rb.x29, sp := rb.sp } rb →
        Reaches onExit (pl.atomAddr freadAtom.id + 176#64)
          (CodeAtomLoaded freadAtom pl ∗ ctxTr ∗ ctxRd ∗ ctxUlk ∗ regsOwn rb ∗
           ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
           ptsTo (rb0.sp - 80#64 + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
           ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.x21 ++ leBytes64 rb0.x22) ∗
           ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x23 ++ leBytes64 rb0.x24) ∗
           ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 rb0.x25 ++ leBytes64 rb0.x26) ∗
           StackBelow (rb0.sp - 80#64) (cap - 80) ∗ P)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ sepExists fun rb' =>
            ⌜CalleeSavedPreserved rb0 rb'⌝ ∗ regsOwn rb' ∗ StackBelow rb0.sp cap ∗
            ⌜rb'.x0 = if size = 0#64 then 0#64
                      else if (size * nmemb - rem) + BitVec.ofNat 64 (chunks.map List.length).sum = size * nmemb then nmemb
                      else ((size * nmemb - rem) + BitVec.ofNat 64 (chunks.map List.length).sum) / size⌝ ∗ Q) := by
  intro chunks
  induction chunks with
  | nil =>
    intro stop dst rem P Q1 hSteps hUlkEnd hSumLe hFull hNotFull rb h19 h20 h21 h22 h23 h24 h25 h29 hsprb hcs
    have hcapUlk : 80 + ulkStk ≤ cap := by omega
    have hrb : rb = { rb with x19 := rem, x20 := f, x21 := dst,
                              x22 := (if size = 0#64 then 0#64 else nmemb),
                              x23 := size, x24 := size * nmemb,
                              x25 := BitVec.zeroExtend 64 lkRet,
                              x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } := by
      cases rb; dsimp only at h19 h20 h21 h22 h23 h24 h25 h29 hsprb
      subst h19 h20 h21 h22 h23 h24 h25 h29 hsprb; rfl
    rw [hrb]
    cases stop with
    | full =>
      obtain ⟨hrem0, hPQ⟩ := hSteps
      subst hrem0
      sym_steps
      have hretEq : (if size = 0#64 then 0#64
                     else if size * nmemb - 0#64 + BitVec.ofNat 64 (List.map List.length ([] : List (List (BitVec 8)))).sum = size * nmemb then nmemb
                     else (size * nmemb - 0#64 + BitVec.ofNat 64 (List.map List.length ([] : List (List (BitVec 8)))).sum) / size) =
                    (if size = 0#64 then 0#64 else nmemb) := by simp
      rw [hretEq]
      refine Reaches.mono_pre (P' := Q1 ∗ _)
        (Entails.trans (by sep_perm) (sepConj_mono hPQ Entails.rfl)) ?_
      refine Reaches.mono_pre (by sep_cancel)
        (fread_exit_full_ok onExit pl rb0 cap f size nmemb lkRet ulkStk Q1 Q
          hsp hspb hcapUlk hVenUlk2 hUlkEnd _ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
                x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x27_eq := hcs.x27_eq, x28_eq := hcs.x28_eq, d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq,
                d10_eq := hcs.d10_eq, d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
                d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }
    | toreadFail trRet =>
      obtain ⟨hremNe, htrNe, hTr⟩ := hSteps
      have hne0 : (rem == 0#64) = false := beq_false_of_ne hremNe
      have hcsOuter := hcs
      sym_branch
      sym_steps
      sym_call hTr
      refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = trRet⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun htr => ?_)
      sym_steps
      rw [mov_w_trunc32_fr, htr]
      have htrB : (trRet != 0#32) = true := by simp [htrNe]
      sym_branch
      have hretEq : (if size = 0#64 then 0#64
                     else if size * nmemb - rem + BitVec.ofNat 64 (List.map List.length ([] : List (List (BitVec 8)))).sum = size * nmemb then nmemb
                     else (size * nmemb - rem + BitVec.ofNat 64 (List.map List.length ([] : List (List (BitVec 8)))).sum) / size) =
                    (size * nmemb - rem) / size := by
        by_cases hs0 : size = 0#64
        · subst hs0; simp
        · have hneTot : size * nmemb - rem ≠ size * nmemb := bv_sub_ne_self_fr (size * nmemb) rem hremNe
          simp [hs0, hneTot]
      rw [hretEq]
      refine Reaches.mono_pre (by sep_cancel)
        (fread_exit_short_ok onExit pl rb0 cap f size (size * nmemb) rem lkRet ulkStk Q1 Q
          hsp hspb hcapUlk hVenUlk1 hUlkEnd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
                x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x27_eq := hcsOuter.x27_eq, x28_eq := hcsOuter.x28_eq,
                d8_eq := hcs.d8_eq.trans hcsOuter.d8_eq, d9_eq := hcs.d9_eq.trans hcsOuter.d9_eq,
                d10_eq := hcs.d10_eq.trans hcsOuter.d10_eq, d11_eq := hcs.d11_eq.trans hcsOuter.d11_eq,
                d12_eq := hcs.d12_eq.trans hcsOuter.d12_eq, d13_eq := hcs.d13_eq.trans hcsOuter.d13_eq,
                d14_eq := hcs.d14_eq.trans hcsOuter.d14_eq, d15_eq := hcs.d15_eq.trans hcsOuter.d15_eq }
    | readZero =>
      obtain ⟨hremNe, readFn, dqR, M, hTr, hRd⟩ := hSteps
      have hne0 : (rem == 0#64) = false := beq_false_of_ne hremNe
      have hcsOuter := hcs
      sym_branch
      sym_steps
      sym_call hTr
      have hcsTr := hcs
      refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun htr => ?_)
      sym_steps
      rw [mov_w_trunc32_fr, htr]
      have hlenRf : (leBytes64 readFn).length = 8 := leBytes64_len_fr _
      sym_steps
      sym_call hRd
      refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _) (by sep_perm)
        (Reaches.pure_left fun hrd => ?_)
      rw [hrd]
      sym_steps
      have hretEq : (if size = 0#64 then 0#64
                     else if size * nmemb - rem + BitVec.ofNat 64 (List.map List.length ([] : List (List (BitVec 8)))).sum = size * nmemb then nmemb
                     else (size * nmemb - rem + BitVec.ofNat 64 (List.map List.length ([] : List (List (BitVec 8)))).sum) / size) =
                    (size * nmemb - rem) / size := by
        by_cases hs0 : size = 0#64
        · subst hs0; simp
        · have hneTot : size * nmemb - rem ≠ size * nmemb := bv_sub_ne_self_fr (size * nmemb) rem hremNe
          simp [hs0, hneTot]
      rw [hretEq]
      refine Reaches.mono_pre (by sep_cancel)
        (fread_exit_short_ok onExit pl rb0 cap f size (size * nmemb) rem lkRet ulkStk Q1 Q
          hsp hspb hcapUlk hVenUlk1 hUlkEnd _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
                x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x29_eq := rfl, sp_eq := rfl,
                x27_eq := hcsOuter.x27_eq, x28_eq := hcsOuter.x28_eq,
                d8_eq := hcs.d8_eq.trans (hcsTr.d8_eq.trans hcsOuter.d8_eq),
                d9_eq := hcs.d9_eq.trans (hcsTr.d9_eq.trans hcsOuter.d9_eq),
                d10_eq := hcs.d10_eq.trans (hcsTr.d10_eq.trans hcsOuter.d10_eq),
                d11_eq := hcs.d11_eq.trans (hcsTr.d11_eq.trans hcsOuter.d11_eq),
                d12_eq := hcs.d12_eq.trans (hcsTr.d12_eq.trans hcsOuter.d12_eq),
                d13_eq := hcs.d13_eq.trans (hcsTr.d13_eq.trans hcsOuter.d13_eq),
                d14_eq := hcs.d14_eq.trans (hcsTr.d14_eq.trans hcsOuter.d14_eq),
                d15_eq := hcs.d15_eq.trans (hcsTr.d15_eq.trans hcsOuter.d15_eq) }
  | cons c cs ih =>
    intro stop dst rem P Q1 hSteps hUlkEnd hSumLe hFull hNotFull rb h19 h20 h21 h22 h23 h24 h25 h29 hsprb hcs
    obtain ⟨hcPos, hcLe, readFn, dqR, M1, M2, hTr, hRd, hRest⟩ := hSteps
    have hremNe : rem ≠ 0#64 := by
      intro h0; subst h0; have h0n : (0#64 : BitVec 64).toNat = 0 := rfl; omega
    have hrb : rb = { rb with x19 := rem, x20 := f, x21 := dst,
                              x22 := (if size = 0#64 then 0#64 else nmemb),
                              x23 := size, x24 := size * nmemb,
                              x25 := BitVec.zeroExtend 64 lkRet,
                              x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64 } := by
      cases rb; dsimp only at h19 h20 h21 h22 h23 h24 h25 h29 hsprb
      subst h19 h20 h21 h22 h23 h24 h25 h29 hsprb; rfl
    rw [hrb]
    have hne0 : (rem == 0#64) = false := beq_false_of_ne hremNe
    have hcsOuter := hcs
    sym_branch
    sym_steps
    sym_call hTr
    have hcsTr := hcs
    refine Reaches.mono_pre (P' := ⌜BitVec.truncate 32 rb_ret.x0 = 0#32⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun htr => ?_)
    sym_steps
    rw [mov_w_trunc32_fr, htr]
    have hlenRf : (leBytes64 readFn).length = 8 := leBytes64_len_fr _
    sym_steps
    sym_call hRd
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 c.length⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hrd => ?_)
    rw [hrd]
    have hc64 : c.length < 2 ^ 64 := by have := rem.isLt; omega
    have hcNe0 : (BitVec.ofNat 64 c.length != 0#64) = true := by
      have : BitVec.ofNat 64 c.length ≠ 0#64 := by
        intro h0; have := congrArg BitVec.toNat h0
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64] at this; omega
      simp [this]
    sym_branch
    sym_step; sym_step
    have hremSub : (rem - BitVec.ofNat 64 c.length).toNat = rem.toNat - c.length := by
      have hleBv : BitVec.ofNat 64 c.length ≤ rem := by
        simp only [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]; exact hcLe
      rw [BitVec.toNat_sub_of_le hleBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]
    have hsumCons : (List.map List.length (c :: cs)).sum = c.length + (List.map List.length cs).sum := by simp
    have hdoneEq : size * nmemb - (rem - BitVec.ofNat 64 c.length) + BitVec.ofNat 64 (List.map List.length cs).sum =
        size * nmemb - rem + BitVec.ofNat 64 (List.map List.length (c :: cs)).sum := by
      rw [hsumCons, BitVec.ofNat_add]
      exact bv_sub_sub_add_fr (size * nmemb) rem (BitVec.ofNat 64 c.length) (BitVec.ofNat 64 (List.map List.length cs).sum)
    rw [← hdoneEq]
    refine Reaches.mono_pre (by sep_cancel)
      (ih stop (dst + BitVec.ofNat 64 c.length) (rem - BitVec.ofNat 64 c.length) M2 Q1 hRest hUlkEnd
        (by rw [hremSub]; simp at hSumLe; omega)
        (fun h => by rw [hremSub]; have := hFull h; simp at this; omega)
        (fun h => by rw [hremSub]; have := hNotFull h; simp at this; omega)
        _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
              x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x29_eq := rfl, sp_eq := rfl,
              x27_eq := hcsOuter.x27_eq, x28_eq := hcsOuter.x28_eq,
              d8_eq := hcs.d8_eq.trans (hcsTr.d8_eq.trans hcsOuter.d8_eq),
              d9_eq := hcs.d9_eq.trans (hcsTr.d9_eq.trans hcsOuter.d9_eq),
              d10_eq := hcs.d10_eq.trans (hcsTr.d10_eq.trans hcsOuter.d10_eq),
              d11_eq := hcs.d11_eq.trans (hcsTr.d11_eq.trans hcsOuter.d11_eq),
              d12_eq := hcs.d12_eq.trans (hcsTr.d12_eq.trans hcsOuter.d12_eq),
              d13_eq := hcs.d13_eq.trans (hcsTr.d13_eq.trans hcsOuter.d13_eq),
              d14_eq := hcs.d14_eq.trans (hcsTr.d14_eq.trans hcsOuter.d14_eq),
              d15_eq := hcs.d15_eq.trans (hcsTr.d15_eq.trans hcsOuter.d15_eq) }

private theorem fread_unlocked_unbuf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    (dest size nmemb f rpos : BitVec 64) (mode lock : BitVec 32) (dqLock : Dfrac)
    (chunks : List (List (BitVec 8))) (stop : FreadStop)
    (trStk rdStk : Nat) (P Q : SepProp)
    (hVenTr : pl.veneerAt freadAtom.id 184 = none)
    (hVenUlk1 : pl.veneerAt freadAtom.id 160 = none)
    (hVenUlk2 : pl.veneerAt freadAtom.id 268 = none)
    (hSteps : FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dest (size * nmemb) chunks stop
      (ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rpos) ∗
       ptsTo (f + 0x88#64) .full (leBytes32 ((mode - 1#32) ||| mode)) ∗ P) Q) :
    AbiCallOk onExit (pl.atomAddr freadAtom.id)
      (CodeAtomLoaded freadAtom pl ∗ ctxTr ∗ ctxRd)
      (freadUnlockedUnbufSpec dest size nmemb f rpos mode lock dqLock chunks stop trStk rdStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [freadUnlockedUnbufSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = dest ∧ rb0.x1 = size ∧ rb0.x2 = nmemb ∧ rb0.x3 = f ∧
      lock.toInt < 0 ∧ (chunks.map List.length).sum ≤ (size * nmemb).toNat ∧
      (stop = .full → (chunks.map List.length).sum = (size * nmemb).toNat) ∧
      (stop ≠ .full → (chunks.map List.length).sum < (size * nmemb).toNat) ∧
      (∀ c ∈ chunks, 0 < c.length)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hlt, hSumLe, hFull, hNotFull, _⟩ => ?_)
  have hcap80 : 80 ≤ cap := by omega
  sym_stack_alloc 80
  rw [← hx0] at hSteps
  rw [← hx1, ← hx2] at hSteps hSumLe hFull hNotFull ⊢
  rw [← hx3] at hSteps ⊢
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 80#64) 16 ∗ ptsToUninit (rb0.sp - 80#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 80#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 80#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 80#64 + 64#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_80_fr (rb0.sp - 80#64)) Entails.rfl)) ?_
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_fr _
  have hlenRp : (leBytes64 rpos ++ leBytes64 rpos).length = 16 := leBytes64_pair_len_fr _ _
  have hlenMd : (leBytes32 mode).length = 4 := leBytes32_len_fr _
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_fr lock hlt
  sym_branch
  sym_steps
  rw [trunc32_mode_step_fr]
  have hcsel : (if (rb0.x1 != 0#64) = true then rb0.x2 else 0#64) =
      (if rb0.x1 = 0#64 then 0#64 else rb0.x2) := by
    by_cases h0 : rb0.x1 = 0#64 <;> simp [h0]
  have hsub0 : rb0.x1 * rb0.x2 - rb0.x1 * rb0.x2 + BitVec.ofNat 64 (List.map List.length chunks).sum =
      BitVec.ofNat 64 (List.map List.length chunks).sum := by
    rw [BitVec.sub_self, BitVec.zero_add]
  rw [← hsub0]
  refine Reaches.conseq (by sep_cancel)
    (fun pc' => by
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono Entails.rfl ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      sep_perm)
    (Reaches.frame (R := ptsTo (rb0.x3 + 0x8c#64) dqLock (leBytes32 lock))
      (fread_loop_ok onExit pl (ctxUlk := emp) rb0 cap rb0.x3 rb0.x1 rb0.x2 0#32 trStk rdStk 0 Q
        hsp hsp_bound (by omega) hVenTr hVenUlk1 hVenUlk2
        chunks stop rb0.x0 (rb0.x1 * rb0.x2) _ Q hSteps (by simp; exact Entails.rfl)
        hSumLe hFull hNotFull _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · rfl
  · rfl
  · rfl
  · exact hcsel
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x29_eq := rfl, sp_eq := rfl }

private theorem fread_unlocked_buf_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ctxMc ctxTr ctxRd : SepProp}
    [SepPersistent ctxMc] [SepPersistent ctxTr] [SepPersistent ctxRd]
    (dest size nmemb f rpos rend : BitVec 64) (mode lock : BitVec 32) (dqLock : Dfrac)
    (chunks : List (List (BitVec 8))) (stop : FreadStop)
    (mcStk trStk rdStk : Nat) (P M Q : SepProp)
    (hVenMc : pl.veneerAt freadAtom.id 116 = none)
    (hVenTr : pl.veneerAt freadAtom.id 184 = none)
    (hVenUlk1 : pl.veneerAt freadAtom.id 160 = none)
    (hVenUlk2 : pl.veneerAt freadAtom.id 268 = none)
    (hMc : AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb =>
          ⌜rb.x0 = dest ∧ rb.x1 = rpos ∧
            rb.x2 = (if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb)⌝ ∗ P,
        post := fun _ _ => M })
    (hSteps :
      let k := if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb
      FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk
        (dest + k) (size * nmemb - k) chunks stop
        (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + k) ++ leBytes64 rend) ∗
         ptsTo (f + 0x88#64) .full (leBytes32 ((mode - 1#32) ||| mode)) ∗ M) Q) :
    AbiCallOk onExit (pl.atomAddr freadAtom.id)
      (CodeAtomLoaded freadAtom pl ∗ ctxMc ∗ ctxTr ∗ ctxRd)
      (freadUnlockedBufSpec dest size nmemb f rpos rend mode lock dqLock chunks stop mcStk trStk rdStk P Q) := by
  intro rb0 cap hsp hcap
  dsimp only [freadUnlockedBufSpec] at hcap ⊢
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = dest ∧ rb0.x1 = size ∧ rb0.x2 = nmemb ∧ rb0.x3 = f ∧
      lock.toInt < 0 ∧ rpos ≠ rend ∧
      (chunks.map List.length).sum ≤ (size * nmemb - (if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb)).toNat ∧
      (stop = .full → (chunks.map List.length).sum = (size * nmemb - (if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb)).toNat) ∧
      (stop ≠ .full → (chunks.map List.length).sum < (size * nmemb - (if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb)).toNat) ∧
      (∀ c ∈ chunks, 0 < c.length)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hlt, hrne, hSumLe, hFull, hNotFull, _⟩ => ?_)
  have hcap80 : 80 ≤ cap := by omega
  sym_stack_alloc 80
  rw [← hx0] at hMc hSteps
  rw [← hx1, ← hx2] at hMc hSteps hSumLe hFull hNotFull ⊢
  rw [← hx3] at hSteps ⊢
  let k : BitVec 64 := if rend - rpos ≤ rb0.x1 * rb0.x2 then rend - rpos else rb0.x1 * rb0.x2
  refine Reaches.mono_pre
    (P' := (ptsToUninit (rb0.sp - 80#64) 16 ∗ ptsToUninit (rb0.sp - 80#64 + 16#64) 16 ∗
            ptsToUninit (rb0.sp - 80#64 + 32#64) 16 ∗ ptsToUninit (rb0.sp - 80#64 + 48#64) 16 ∗
            ptsToUninit (rb0.sp - 80#64 + 64#64) 16) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono (split_ptsToUninit_80_fr (rb0.sp - 80#64)) Entails.rfl)) ?_
  have hlenLk : (leBytes32 lock).length = 4 := leBytes32_len_fr _
  have hlenRp : (leBytes64 rpos ++ leBytes64 rend).length = 16 := leBytes64_pair_len_fr _ _
  have hlenMd : (leBytes32 mode).length = 4 := leBytes32_len_fr _
  sym_steps
  have hb31 : (BitVec.zeroExtend 64 lock).getLsbD 31 = true := bit31_of_lt_zero_fr lock hlt
  sym_branch
  sym_steps
  rw [trunc32_mode_step_fr]
  have hneq : (rpos == rend) = false := beq_false_of_ne hrne
  sym_branch
  sym_steps
  have hcselK : (if (decide (rend - rpos ≤ rb0.x1 * rb0.x2)) = true then rend - rpos else rb0.x1 * rb0.x2) = k := by
    dsimp only [k]; by_cases hle : rend - rpos ≤ rb0.x1 * rb0.x2 <;> simp [hle]
  try rw [hcselK]
  sym_call hMc
  have hSplitRp : ptsTo (rb0.x3 + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rend) ⊢
      ptsTo (rb0.x3 + 0x08#64) .full (leBytes64 rpos) ∗ ptsTo (rb0.x3 + 0x10#64) .full (leBytes64 rend) := by
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 rpos).length = 8 by simp [leBytes64],
        show rb0.x3 + 0x08#64 + 8#64 = rb0.x3 + 0x10#64 by bv_omega]; exact Entails.rfl
  have hJoinRp : ptsTo (rb0.x3 + 0x08#64) .full (leBytes64 (rpos + k)) ∗ ptsTo (rb0.x3 + 0x10#64) .full (leBytes64 rend) ⊢
      ptsTo (rb0.x3 + 0x08#64) .full (leBytes64 (rpos + k) ++ leBytes64 rend) := by
    rw [ptsTo_append (by simp [leBytes64]), show (leBytes64 (rpos + k)).length = 8 by simp [leBytes64],
        show rb0.x3 + 0x08#64 + 8#64 = rb0.x3 + 0x10#64 by bv_omega]; exact Entails.rfl
  have hlenRp8 : (leBytes64 rpos).length = 8 := leBytes64_len_fr _
  refine Reaches.mono_pre
    (P' := (ptsTo (rb0.x3 + 0x08#64) .full (leBytes64 rpos) ∗ ptsTo (rb0.x3 + 0x10#64) .full (leBytes64 rend)) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hSplitRp Entails.rfl)) ?_
  sym_steps
  refine Reaches.mono_pre
    (P' := ptsTo (rb0.x3 + 0x08#64) .full (leBytes64 (rpos + k) ++ leBytes64 rend) ∗ _)
    (Entails.trans (by sep_perm) (sepConj_mono hJoinRp Entails.rfl)) ?_
  have hcsel : (if (rb0.x1 != 0#64) = true then rb0.x2 else 0#64) =
      (if rb0.x1 = 0#64 then 0#64 else rb0.x2) := by
    by_cases h0 : rb0.x1 = 0#64 <;> simp [h0]
  have hsumEq : (rb0.x1 * rb0.x2 - (rb0.x1 * rb0.x2 - k)) + BitVec.ofNat 64 (List.map List.length chunks).sum =
      BitVec.ofNat 64 (k.toNat + (List.map List.length chunks).sum) := by
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  rw [← hsumEq]
  refine Reaches.conseq (by sep_cancel)
    (fun pc' => by
      refine Entails.trans (by sep_perm) ?_
      refine sepConj_mono Entails.rfl ?_
      rw [sepExists_sepConj_left]
      refine sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb')
      sep_perm)
    (Reaches.frame (R := ctxMc ∗ ptsTo (rb0.x3 + 0x8c#64) dqLock (leBytes32 lock))
      (fread_loop_ok onExit pl (ctxUlk := emp) rb0 cap rb0.x3 rb0.x1 rb0.x2 0#32 trStk rdStk 0 Q
        hsp hsp_bound (by omega) hVenTr hVenUlk1 hVenUlk2
        chunks stop (rb0.x0 + k) (rb0.x1 * rb0.x2 - k) _ Q hSteps (by simp; exact Entails.rfl)
        hSumLe hFull hNotFull _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_))
  · rfl
  · rfl
  · rfl
  · exact hcsel
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact { x19_eq := rfl, x20_eq := rfl, x21_eq := rfl, x22_eq := rfl, x23_eq := rfl,
            x24_eq := rfl, x25_eq := rfl, x26_eq := rfl, x29_eq := rfl, sp_eq := rfl,
            x27_eq := rfl, x28_eq := rfl,
            d8_eq := hcs.d8_eq, d9_eq := hcs.d9_eq, d10_eq := hcs.d10_eq,
            d11_eq := hcs.d11_eq, d12_eq := hcs.d12_eq, d13_eq := hcs.d13_eq,
            d14_eq := hcs.d14_eq, d15_eq := hcs.d15_eq }

/-! ## 4. Public Interface -/

public section

/-- Persistent code context for `fread`. -/
@[expose] def stdioFreadCodeCtx (pl : LinkPlacement) : SepProp :=
  CodeAtomLoaded freadAtom pl

instance instSepPersistentStdioFreadCodeCtx (pl : LinkPlacement) :
    SepPersistent (stdioFreadCodeCtx pl) := by
  unfold stdioFreadCodeCtx; infer_instance

/-- Placement conditions for `fread`. -/
@[expose] def StdioFreadPlacement (pl : LinkPlacement) : Prop :=
  pl.symAddr "fread" = pl.atomAddr freadAtom.id ∧
  pl.veneerAt freadAtom.id 116 = none ∧
  pl.veneerAt freadAtom.id 144 = none ∧
  pl.veneerAt freadAtom.id 160 = none ∧
  pl.veneerAt freadAtom.id 184 = none ∧
  pl.veneerAt freadAtom.id 268 = none

/-- Existential interface bundle for `fread`. -/
structure StdioFreadIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement) where
  Ctx : SepProp
  [isPers : SepPersistent Ctx]
  fread_unlocked_unbuf_ok : ∀ {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
      (dest size nmemb f rpos : BitVec 64) (mode lock : BitVec 32) (dqLock : Dfrac)
      (chunks : List (List (BitVec 8))) (stop : FreadStop)
      (trStk rdStk : Nat) (P Q : SepProp),
    FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dest (size * nmemb) chunks stop
      (ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rpos) ∗
       ptsTo (f + 0x88#64) .full (leBytes32 ((mode - 1#32) ||| mode)) ∗ P) Q →
    AbiCallOk onExit (pl.symAddr "fread") (Ctx ∗ ctxTr ∗ ctxRd)
      (freadUnlockedUnbufSpec dest size nmemb f rpos mode lock dqLock chunks stop trStk rdStk P Q)
  fread_unlocked_buf_ok : ∀ {ctxMc ctxTr ctxRd : SepProp}
      [SepPersistent ctxMc] [SepPersistent ctxTr] [SepPersistent ctxRd]
      (dest size nmemb f rpos rend : BitVec 64) (mode lock : BitVec 32) (dqLock : Dfrac)
      (chunks : List (List (BitVec 8))) (stop : FreadStop)
      (mcStk trStk rdStk : Nat) (P M Q : SepProp),
    AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb =>
          ⌜rb.x0 = dest ∧ rb.x1 = rpos ∧
            rb.x2 = (if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb)⌝ ∗ P,
        post := fun _ _ => M } →
    (let k := if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb
     FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk
       (dest + k) (size * nmemb - k) chunks stop
       (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + k) ++ leBytes64 rend) ∗
        ptsTo (f + 0x88#64) .full (leBytes32 ((mode - 1#32) ||| mode)) ∗ M) Q) →
    AbiCallOk onExit (pl.symAddr "fread") (Ctx ∗ ctxMc ∗ ctxTr ∗ ctxRd)
      (freadUnlockedBufSpec dest size nmemb f rpos rend mode lock dqLock chunks stop mcStk trStk rdStk P Q)

attribute [instance] StdioFreadIface.isPers

/-- Build `StdioFreadIface` from `StdioFreadPlacement`. -/
def mkStdioFreadIface (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioFreadPlacement pl) : StdioFreadIface onExit pl where
  Ctx := stdioFreadCodeCtx pl
  fread_unlocked_unbuf_ok dest size nmemb f rpos mode lock dqLock chunks stop trStk rdStk P Q hSteps := by
    obtain ⟨hFr, _, _, hv1, hv2, hv3⟩ := hPl; rw [hFr]
    exact fread_unlocked_unbuf_atom_ok onExit pl dest size nmemb f rpos mode lock dqLock chunks stop trStk rdStk P Q hv2 hv1 hv3 hSteps
  fread_unlocked_buf_ok dest size nmemb f rpos rend mode lock dqLock chunks stop mcStk trStk rdStk P M Q hMc hSteps := by
    obtain ⟨hFr, hvMc, _, hv1, hv2, hv3⟩ := hPl; rw [hFr]
    exact fread_unlocked_buf_atom_ok onExit pl dest size nmemb f rpos rend mode lock dqLock chunks stop mcStk trStk rdStk P M Q hvMc hv2 hv1 hv3 hMc hSteps

theorem mkStdioFreadIface_ctx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (hPl : StdioFreadPlacement pl) :
    (mkStdioFreadIface onExit pl hPl).Ctx = stdioFreadCodeCtx pl := by rfl

@[fn_spec "fread"]
theorem fread_unlocked_unbuf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxTr ctxRd : SepProp} [SepPersistent ctxTr] [SepPersistent ctxRd]
    (dest size nmemb f rpos : BitVec 64) (mode lock : BitVec 32) (dqLock : Dfrac)
    (chunks : List (List (BitVec 8))) (stop : FreadStop)
    (trStk rdStk : Nat) (P Q : SepProp)
    (hsym : pl.symAddr "fread" = pl.atomAddr freadAtom.id)
    (hv1 : pl.veneerAt freadAtom.id 160 = none)
    (hv2 : pl.veneerAt freadAtom.id 184 = none)
    (hv3 : pl.veneerAt freadAtom.id 268 = none)
    (hSteps : FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk dest (size * nmemb) chunks stop
      (ptsTo (f + 0x08#64) .full (leBytes64 rpos ++ leBytes64 rpos) ∗
       ptsTo (f + 0x88#64) .full (leBytes32 ((mode - 1#32) ||| mode)) ∗ P) Q) :
    AbiCallOk onExit (pl.symAddr "fread")
      (CodeAtomLoaded freadAtom pl ∗ ctxTr ∗ ctxRd)
      (freadUnlockedUnbufSpec dest size nmemb f rpos mode lock dqLock chunks stop trStk rdStk P Q) := by
  rw [hsym]
  exact fread_unlocked_unbuf_atom_ok onExit pl dest size nmemb f rpos mode lock dqLock chunks stop trStk rdStk P Q hv2 hv1 hv3 hSteps

@[fn_spec "fread"]
theorem fread_unlocked_buf_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctxMc ctxTr ctxRd : SepProp}
    [SepPersistent ctxMc] [SepPersistent ctxTr] [SepPersistent ctxRd]
    (dest size nmemb f rpos rend : BitVec 64) (mode lock : BitVec 32) (dqLock : Dfrac)
    (chunks : List (List (BitVec 8))) (stop : FreadStop)
    (mcStk trStk rdStk : Nat) (P M Q : SepProp)
    (hsym : pl.symAddr "fread" = pl.atomAddr freadAtom.id)
    (hvMc : pl.veneerAt freadAtom.id 116 = none)
    (hv1 : pl.veneerAt freadAtom.id 160 = none)
    (hv2 : pl.veneerAt freadAtom.id 184 = none)
    (hv3 : pl.veneerAt freadAtom.id 268 = none)
    (hMc : AbiCallOk onExit (pl.symAddr "memcpy") ctxMc
      { stackNeed := mcStk,
        pre := fun rb =>
          ⌜rb.x0 = dest ∧ rb.x1 = rpos ∧
            rb.x2 = (if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb)⌝ ∗ P,
        post := fun _ _ => M })
    (hSteps : let k := if rend - rpos ≤ size * nmemb then rend - rpos else size * nmemb
      FreadLoopSteps onExit pl ctxTr ctxRd f trStk rdStk
        (dest + k) (size * nmemb - k) chunks stop
        (ptsTo (f + 0x08#64) .full (leBytes64 (rpos + k) ++ leBytes64 rend) ∗
         ptsTo (f + 0x88#64) .full (leBytes32 ((mode - 1#32) ||| mode)) ∗ M) Q) :
    AbiCallOk onExit (pl.symAddr "fread")
      (CodeAtomLoaded freadAtom pl ∗ ctxMc ∗ ctxTr ∗ ctxRd)
      (freadUnlockedBufSpec dest size nmemb f rpos rend mode lock dqLock chunks stop mcStk trStk rdStk P Q) := by
  rw [hsym]
  exact fread_unlocked_buf_atom_ok onExit pl dest size nmemb f rpos rend mode lock dqLock chunks stop mcStk trStk rdStk P M Q hvMc hv2 hv1 hv3 hMc hSteps

/-! ## 7. Concrete-Errno `__syscall_ret` and Unbuffered / Error `__stdio_read` Hooks -/

/-- Exact negative-errno contract for `__syscall_ret(-e)` (`1 ≤ e ≤ 4095`): stores
    `BitVec.ofNat 32 e` at `tp - 0xa4#64` and returns `-1#64`. -/
@[expose] def syscallRetErrValSpec (tp : BitVec 64) (e : Nat) (oldErr : BitVec 32) : AbiSpec where
  stackNeed := 32
  pre := fun rb =>
    ⌜1 ≤ e ∧ e ≤ 4095 ∧ rb.x0 = -BitVec.ofNat 64 e⌝ ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErr
  post := fun _ rb' =>
    ⌜rb'.x0 = -1#64⌝ ∗
    tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (BitVec.ofNat 32 e)

theorem syscall_ret_err_val_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (tp : BitVec 64) (e : Nat) (oldErr : BitVec 32)
    (hsym : pl.symAddr "__syscall_ret" = pl.atomAddr VerifiedLibraries.MuslRust.syscall_retAtom.id)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr VerifiedLibraries.MuslRust.errno_locationAtom.id)
    (hven_errno : pl.veneerAt VerifiedLibraries.MuslRust.syscall_retAtom.id 0x24 = none) :
    AbiCallOk onExit (pl.symAddr "__syscall_ret")
      (CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl ∗
       CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl)
      (syscallRetErrValSpec tp e oldErr) := by
  rw [hsym]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only [syscallRetErrValSpec]
  refine Reaches.mono_pre (P' := ⌜1 ≤ e ∧ e ≤ 4095 ∧ rb0.x0 = -BitVec.ofNat 64 e⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨he1, he2, hx0⟩ => ?_)
  sym_stack_alloc 32
  sym_steps
  sym_branch hbr
  · have hneg : -(BitVec.truncate 32 (-BitVec.ofNat 64 e)) = BitVec.ofNat 32 e := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_neg, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    have hErr := (VerifiedLibraries.MuslRust.errno_location_alias_sym_ok (onExit := onExit) tp hsym_errno).mono_ctx
      (by sep_cancel : (CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl ∗
        CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl) ⊢
        CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl)
    sym_call hErr
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = tp - 0xa4#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hx1 => ?_)
    rw [hx1]; unfold ptsToU32
    sym_steps
    sym_stack_free
    sym_ret
    · have hsub : BitVec.truncate 32 0#64 - BitVec.truncate 32 rb0.x0 = BitVec.ofNat 32 e := by
        rw [hx0]; exact (BitVec.zero_sub _).trans hneg
      rw [hsub]; exact Entails.trans (by sep_cancel) (bupd_intro _)
  · exfalso
    have hhi : ConditionHolds CondCode.HI (addPState rb0.x0 4096#64) = true := by
      have hEq : rb0.x0 = BitVec.ofNat 64 (2 ^ 64 - e) := by
        rw [hx0]; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_neg]; omega
      rw [hEq, addPState]
      simp only [ConditionHolds, AddWithCarry, Bool.and_eq_true, Bool.not_eq_true',
        beq_eq_false_iff_ne, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
      refine ⟨?_, ?_⟩
      · rw [BitVec.msb_eq_decide]
        exact decide_eq_true (by
          simp only [BitVec.zeroExtend, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
          omega)
      · intro h0
        have h := congrArg BitVec.toNat h0
        simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_add,
          BitVec.toNat_ofNat] at h
        omega
    rw [hhi] at hbr; cases hbr

private theorem flags_or_const (f c : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 f ||| BitVec.zeroExtend 64 c) = f ||| c := by
  bv_solve

private theorem iov2_encode_eq (b0 l0 b1 l1 : BitVec 64) :
    (leBytes64 b0 ++ (leBytes64 l0 ++ leBytes64 b1) ++ leBytes64 l1) =
      encodeIovecLens [(b0, l0.toNat), (b1, l1.toNat)] := by
  simp [encodeIovecLens, BitVec.ofNat_toNat]

private theorem interactiveReadv2Step_zero_right (avail : List (BitVec 8))
    (queue : List (List (BitVec 8))) (l0 : Nat) :
    let r := interactiveReadStep avail queue l0
    interactiveReadv2Step avail queue l0 0 = (r.1, [], r.2.1, r.2.2) := by
  dsimp only [interactiveReadv2Step]
  split
  · simp [interactiveReadStep]
  · simp [interactiveReadStep]

/-- Generic unbuffered `__stdio_read(f, buf, len)` when `f->buf_size = 0` and `0 < len`:
    invokes `SYS_readv(f->fd, [(buf, len), (f->buf, 0)], 2)` via `hsvc`, sets `F_EOF` (`0x10`)
    and returns `0` if `chunk = []`, or returns `chunk.length` without touching `rpos`/`rend`. -/
@[fn_spec "__stdio_read"]
theorem stdio_read_unbuf_generic_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqBufMeta dqFd : Dfrac}
    {flagsOld fdW32 : BitVec 32} {fBuf : BitVec 64}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    {chunk : MachineRegs → List (BitVec 8)}
    (hpl : StdioReadPlacement pl)
    (hchunk_le : ∀ rb, Φ rb → (chunk rb).length ≤ rb.x2.toNat ∧ (chunk rb).length ≤ MAX_RW_COUNT)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb → 0 < rb.x2.toNat → rb.x2.toNat ≤ MAX_RW_COUNT →
      rSvc.x8 = SYS_READV → rSvc.x0 = fdW32.signExtend 64 →
      (rSvc.x2.truncate 32).toNat = 2 → rSvc.x1.toNat + 32 ≤ USER_VA_LIMIT →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗
          (regsOwn rSvc ∗
            ptsTo rSvc.x1 .full (encodeIovecLens [(rb.x1, rb.x2.toNat), (fBuf, 0)]) ∗
            ptsToUninit rb.x1 rb.x2.toNat ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (regsOwn { rSvc with x0 := BitVec.ofNat 64 (chunk rb).length } ∗
            ptsTo rSvc.x1 .full (encodeIovecLens [(rb.x1, rb.x2.toNat), (fBuf, 0)]) ∗
            ptsTo rb.x1 .full (chunk rb) ∗
            ptsToUninit (rb.x1 + BitVec.ofNat 64 (chunk rb).length) (rb.x2.toNat - (chunk rb).length) ∗
            Q rb))) :
    AbiCallOk onExit (pl.symAddr "__stdio_read")
      (stdioReadCtx pl)
      { stackNeed := 0x70
        pre := fun rb =>
          ⌜0 < rb.x2.toNat ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧ Φ rb⌝ ∗
          ptsToU32 rb.x0 .full flagsOld ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 0#64) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          ptsToUninit rb.x1 rb.x2.toNat ∗ P rb
        post := fun rb rb' =>
          let c := chunk rb
          ⌜rb'.x0 = BitVec.ofNat 64 c.length⌝ ∗
          ptsToU32 rb.x0 .full (if c.isEmpty then flagsOld ||| 0x10#32 else flagsOld) ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 0#64) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          ptsTo rb.x1 .full c ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 c.length) (rb.x2.toNat - c.length) ∗
          Q rb } := by
  obtain ⟨hsym, hsym_sr, hven50, _⟩ := hpl
  rw [hsym]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only
  refine Reaches.mono_pre (P' := ⌜0 < rb0.x2.toNat ∧ rb0.x2.toNat ≤ MAX_RW_COUNT ∧ Φ rb0⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hlenPos, hlenMax, hΦ⟩ => ?_)
  have ⟨hcLe, hcMax⟩ := hchunk_le rb0 hΦ
  have hx2Ne : rb0.x2 ≠ 0#64 := fun h => by rw [h] at hlenPos; simp at hlenPos
  sym_stack_alloc 0x50
  unfold stdioReadCtx ptsToU32
  sym_steps
  sym_branch hcbz
  · exfalso; exact hx2Ne (by simpa [BitVec.sub_zero] using hcbz)
  · sym_steps
    -- Merge iov[0..1] (32 bytes at sp_frame + 0x30) for SYS_readv
    have hIovJoin :
        (ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x1) ∗
         ptsTo (rb0.sp - 80#64 + 16#64 + 16#64 + 8#64 + 16#64) .full (leBytes64 rb0.x2 ++ leBytes64 fBuf) ∗
         ptsTo (rb0.sp - 80#64 + 72#64) .full (leBytes64 0#64)) ⊢
        ptsTo (rb0.sp - 80#64 + 48#64) .full (encodeIovecLens [(rb0.x1, rb0.x2.toNat), (fBuf, 0)]) := by
      have ha1 : (rb0.sp - 80#64 + 48#64) + BitVec.ofNat 64 (leBytes64 rb0.x1).length =
          rb0.sp - 80#64 + 16#64 + 16#64 + 8#64 + 16#64 := by
        simp only [leBytes64_length]; bv_omega
      have ha2 : (rb0.sp - 80#64 + 48#64) + BitVec.ofNat 64 (leBytes64 rb0.x1 ++ (leBytes64 rb0.x2 ++ leBytes64 fBuf)).length =
          rb0.sp - 80#64 + 72#64 := by
        simp only [List.length_append, leBytes64_length]; bv_omega
      have h1 := ptsTo_append (addr := rb0.sp - 80#64 + 48#64) (dq := .full)
        (bs1 := leBytes64 rb0.x1) (bs2 := leBytes64 rb0.x2 ++ leBytes64 fBuf) (by simp)
      rw [ha1] at h1
      have h2 := ptsTo_append (addr := rb0.sp - 80#64 + 48#64) (dq := .full)
        (bs1 := leBytes64 rb0.x1 ++ (leBytes64 rb0.x2 ++ leBytes64 fBuf)) (bs2 := leBytes64 0#64) (by simp)
      rw [ha2, iov2_encode_eq] at h2
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono (Entails.of_eq h1.symm) Entails.rfl) (Entails.of_eq h2.symm))
    have hIovSplit :
        ptsTo (rb0.sp - 80#64 + 48#64) .full (encodeIovecLens [(rb0.x1, rb0.x2.toNat), (fBuf, 0)]) ⊢
        ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x1) ∗
        ptsTo (rb0.sp - 80#64 + 56#64) .full (leBytes64 rb0.x2) ∗
        ptsTo (rb0.sp - 80#64 + 64#64) .full (leBytes64 fBuf ++ leBytes64 0#64) := by
      have h0 : (0 : Nat) = (0#64 : BitVec 64).toNat := rfl
      rw [h0, ← iov2_encode_eq rb0.x1 rb0.x2 fBuf 0#64]
      simp only [List.append_assoc]
      have h1 := ptsTo_append (addr := rb0.sp - 80#64 + 48#64) (dq := .full)
        (bs1 := leBytes64 rb0.x1) (bs2 := leBytes64 rb0.x2 ++ (leBytes64 fBuf ++ leBytes64 0#64)) (by simp)
      have ha1 : (rb0.sp - 80#64 + 48#64) + BitVec.ofNat 64 (leBytes64 rb0.x1).length = rb0.sp - 80#64 + 56#64 := by
        simp only [leBytes64_length]; bv_omega
      rw [ha1] at h1
      have h2 := ptsTo_append (addr := rb0.sp - 80#64 + 56#64) (dq := .full)
        (bs1 := leBytes64 rb0.x2) (bs2 := leBytes64 fBuf ++ leBytes64 0#64) (by simp)
      have ha2 : (rb0.sp - 80#64 + 56#64) + BitVec.ofNat 64 (leBytes64 rb0.x2).length = rb0.sp - 80#64 + 64#64 := by
        simp only [leBytes64_length]; bv_omega
      rw [ha2] at h2
      rw [h1, h2]; sep_perm
    refine Reaches.mono_pre (P' := ptsTo (rb0.sp - 80#64 + 48#64) .full (encodeIovecLens [(rb0.x1, rb0.x2.toNat), (fBuf, 0)]) ∗ _)
      (by sep_apply hIovJoin; sep_perm)
      (Reaches_ptsTo_va_bound (by simp [encodeIovecLens, leBytes64]) fun hvec_va => ?_)
    have hvec_va' : (rb0.sp - 80#64 + 48#64).toNat + 32 ≤ USER_VA_LIMIT := by
      simpa [encodeIovecLens] using hvec_va
    have hcodeSvc := codeAtomLoaded_word_noReloc
      (atom := stdio_readAtom) (pl := pl) (off := 0x4c)
      (hoff_align := by decide) (hoff_bound := by decide +kernel) (hnone := by decide +kernel) (halign_atom := by decide)
    have hwordSvc : Arm64.word32OfBytesLE stdio_readAtom.bytes 0x4c = svc0InstrWord := by decide +kernel
    rw [hwordSvc] at hcodeSvc
    refine Reaches.mono_pre (P' := ⌜(pl.atomAddr stdio_readAtom.id + 0x4c#64).toNat % 4 = 0⌝ ∗
        codeAt (pl.atomAddr stdio_readAtom.id + 0x4c#64) (leBytes32 svc0InstrWord) ∗ _)
      (by
        have hd := Entails.trans (Entails.of_eq (pers_dup (CodeAtomLoaded stdio_readAtom pl)))
          (sepConj_mono Entails.rfl hcodeSvc)
        sep_apply hd; sep_perm)
      (Reaches.pure_left fun hpcAlign => ?_)
    let rSvc : MachineRegs := { rb0 with
      x0 := BitVec.signExtend 64 fdW32
      x1 := rb0.sp - 80#64 + 48#64
      x2 := 2#64
      x3 := rb0.x2
      x8 := 65#64
      x19 := rb0.x0
      x20 := rb0.x1
      x21 := rb0.x2
      x29 := rb0.sp - 80#64
      sp := rb0.sp - 80#64
      pstate := subPState 0#64 0#64 }
    have hStepSvc := hsvc _ rb0 rSvc hpcAlign hΦ hlenPos hlenMax rfl rfl rfl hvec_va'
    refine Reaches.bind (Reaches.mono_pre (by dsimp only [rSvc]; sep_perm) (Reaches.frame _ hStepSvc)) ?_
    intro pc'
    refine Reaches.mono_pre (P' := ⌜pc' = pl.atomAddr stdio_readAtom.id + 0x4c#64 + 4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hpc' => ?_)
    subst hpc'; dsimp only [rSvc]
    have hpc50 : pl.atomAddr stdio_readAtom.id + 0x4c#64 + 4#64 =
        pl.atomAddr stdio_readAtom.id + 0x50#64 := by bv_omega
    rw [hpc50]
    have hSr := (VerifiedLibraries.MuslRust.syscall_ret_sym_fast_ok (onExit := onExit) hsym_sr).mono_ctx
      (by sep_cancel : (CodeAtomLoaded stdio_readAtom pl ∗
        CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl) ⊢
        CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl)
    have hcLtThr : BitVec.ofNat 64 (chunk rb0).length < VerifiedLibraries.MuslRust.syscallErrThreshold := by
      change (BitVec.ofNat 64 (chunk rb0).length).toNat < (0xfffffffffffff001#64 : BitVec 64).toNat
      simp only [BitVec.toNat_ofNat]; unfold MAX_RW_COUNT at hcMax; omega
    refine Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hcLtThr Entails.rfl) (by sep_perm)) ?_
    sym_call hSr
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = BitVec.ofNat 64 (chunk rb0).length⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    rw [hret]
    sym_steps
    sym_branch hle
    · -- cnt ≤ 0 ⇒ chunk = [] ⇒ sets F_EOF (0x10) and returns 0
      have hcZero : (chunk rb0).length = 0 := by
        simp only [BitVec.sle, decide_eq_true_eq, BitVec.toInt, BitVec.toNat_ofNat] at hle
        unfold MAX_RW_COUNT at hcMax; omega
      have hcEmpty : (chunk rb0).isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr hcZero
      sym_steps
      sym_stack_free
      sym_ret
      · rw [hcZero]
      · have hfl : BitVec.truncate 32 (BitVec.zeroExtend 64 flagsOld ||| BitVec.zeroExtend 64
            (BitVec.truncate 32 (if (BitVec.ofNat 64 (chunk rb0).length != 0#64) = true then BitVec.zeroExtend 64 (BitVec.truncate 32 32#64)
              else BitVec.zeroExtend 64 (BitVec.truncate 32 16#64)))) = flagsOld ||| 0x10#32 := by
          rw [hcZero]
          change BitVec.truncate 32 (BitVec.zeroExtend 64 flagsOld ||| BitVec.zeroExtend 64 0x10#32) = flagsOld ||| 0x10#32
          exact flags_or_const flagsOld 0x10#32
        rw [hfl]; exact Entails.trans (by sep_cancel) (bupd_intro _)
    · -- cnt > 0 ⇒ load x3 = [sp+0x38] = len, cmp len, cnt; b.hs +0xc4 (taken since cnt ≤ len)
      have hcPos : 0 < (chunk rb0).length := by
        by_cases h0 : (chunk rb0).length = 0
        · rw [h0] at hle; cases hle
        · omega
      have hcNotEmpty : (chunk rb0).isEmpty = false := by
        cases hc : chunk rb0 with
        | nil => rw [hc] at hcPos; simp at hcPos
        | cons _ _ => rfl
      refine Reaches.mono_pre (by sep_apply hIovSplit; sep_perm) ?_
      sym_steps
      sym_branch hhs
      · sym_steps
        sym_stack_free
        sym_ret
      · exfalso
        rw [decide_eq_false_iff_not, BitVec.le_def, BitVec.toNat_ofNat] at hhs
        unfold MAX_RW_COUNT at hcMax; omega

/-- Unbuffered `__stdio_read(f, buf, len)` on interactive `stdin` (`f->fd = 0`, `f->buf_size = 0`). -/
@[fn_spec "__stdio_read"]
theorem stdio_read_unbuf_stdin_interactive_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (dqBufMeta dqFd : Dfrac)
    (flagsOld : BitVec 32) (fBuf : BitVec 64)
    (len pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (evs : List StdioChannelEvent)
    (hpl : StdioReadPlacement pl)
    (hlenPos : 0 < len) (hlenMax : len ≤ MAX_RW_COUNT) (hbufVa : fBuf.toNat ≤ USER_VA_LIMIT) :
    let res := interactiveReadStep avail queue len
    let c := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    AbiCallOk onExit (pl.symAddr "__stdio_read")
      (stdioReadCtx pl)
      { stackNeed := 0x70
        pre := fun rb =>
          ⌜rb.x2.toNat = len ∧ (closed &&& 1#3) = 0#3⌝ ∗
          ptsToU32 rb.x0 .full flagsOld ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 0#64) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          ptsToUninit rb.x1 len ∗
          stdinInteractive pos avail queue kIn kOut kErr closed ∗ channelTrace evs
        post := fun rb rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 c.length⌝ ∗
          ptsToU32 rb.x0 .full (if c.isEmpty then flagsOld ||| 0x10#32 else flagsOld) ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 0#64) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd 0#32 ∗
          ptsTo rb.x1 .full c ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 c.length) (len - c.length) ∗
          stdinInteractive (pos + c.length) avail' queue' kIn kOut kErr closed ∗
          channelTrace (evs ++ c.map .stdinByte) } := by
  dsimp only
  have hbase := stdio_read_unbuf_generic_sym_ok (onExit := onExit) (pl := pl)
    (dqBufMeta := dqBufMeta) (dqFd := dqFd) (flagsOld := flagsOld) (fdW32 := 0#32) (fBuf := fBuf)
    (Φ := fun rb => rb.x2.toNat = len ∧ (closed &&& 1#3) = 0#3)
    (P := fun _ => stdinInteractive pos avail queue kIn kOut kErr closed ∗ channelTrace evs)
    (Q := fun rb => ⌜rb.x2.toNat = len⌝ ∗
      stdinInteractive (pos + (interactiveReadStep avail queue len).1.length)
        (interactiveReadStep avail queue len).2.1 (interactiveReadStep avail queue len).2.2 kIn kOut kErr closed ∗
      channelTrace (evs ++ (interactiveReadStep avail queue len).1.map .stdinByte))
    (chunk := fun _ => (interactiveReadStep avail queue len).1) hpl
    (fun rb ⟨hlen, _⟩ => by
      have hle : (interactiveReadStep avail queue len).1.length ≤ len := by
        unfold interactiveReadStep
        split
        · cases queue <;> simp <;> omega
        · simp; omega
      omega)
    (fun pc rb rSvc halign ⟨hlen, hopen⟩ _ _ hnr hfd hvlen hvec_va => by
      have hfd0 : rSvc.x0.truncate 32 = 0#32 := by rw [hfd]; decide
      have hStep := Reaches.step_sys_readv2_stdin_interactive (onExit := onExit) (pc := pc) (rb := rSvc)
        (dqIov := .full) (b0 := rb.x1) (b1 := fBuf) (l0 := rb.x2.toNat) (l1 := 0)
        (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
        (closed := closed) (evs := evs) halign hnr hfd0 hopen hvlen hvec_va (by omega) (by omega) (fun _ => hbufVa)
      rw [hlen] at hStep ⊢
      dsimp only at hStep
      rw [interactiveReadv2Step_zero_right] at hStep
      dsimp only at hStep
      simp only [List.length_nil, Nat.add_zero, List.append_nil, Nat.sub_zero,
        ptsTo_nil, ptsToUninit_zero] at hStep
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hStep)
      have hll : len = len := rfl
      exact sepConj_mono Entails.rfl (Entails.trans (pure_sepConj_intro_left hll Entails.rfl) (by sep_perm)))
  refine AbiCallOk.conseq (by dsimp only; omega) (fun rb => ?_) (fun rb rb' => ?_) hbase
  · dsimp only
    refine pure_sepConj_elim_left fun ⟨hlen, hopen⟩ => ?_
    have hp : 0 < rb.x2.toNat ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧ rb.x2.toNat = len ∧ (closed &&& 1#3) = 0#3 :=
      ⟨by omega, by omega, hlen, hopen⟩
    refine Entails.trans (pure_sepConj_intro_left hp Entails.rfl) ?_
    rw [hlen]; sep_perm
  · dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x2.toNat = len⌝ ∗ _) (pure_sepConj_elim_left fun hlen => ?_)
    rw [hlen]; sep_perm

/-- Unbuffered `__stdio_read(f, buf, len)` on a readable `.localFile` (`f->fd = fd ≥ 3`, `f->buf_size = 0`). -/
@[fn_spec "__stdio_read"]
theorem stdio_read_unbuf_file_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (dqBufMeta dqFd dqFs : Dfrac)
    (flagsOld fdW32 : BitVec 32) (fBuf : BitVec 64)
    (len : Nat) (desc : FdEntry) (entries : FsPath → Option FsEntry) (content : List (BitVec 8))
    (hpl : StdioReadPlacement pl)
    (hlenPos : 0 < len) (hlenMax : len ≤ MAX_RW_COUNT) (hbufVa : fBuf.toNat ≤ USER_VA_LIMIT) :
    let fd : BitVec 64 := fdW32.zeroExtend 64
    let c := (content.drop desc.offset).take len
    AbiCallOk onExit (pl.symAddr "__stdio_read")
      (stdioReadCtx pl)
      { stackNeed := 0x70
        pre := fun rb =>
          ⌜rb.x2.toNat = len ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
            desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
            (normalizePath desc.path).isEmpty = false ∧
            entries (normalizePath desc.path) = some (.file content) ∧
            desc.offset + len ≤ MAX_LFS_FILESIZE⌝ ∗
          ptsToU32 rb.x0 .full flagsOld ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 0#64) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          ptsToUninit rb.x1 len ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries
        post := fun rb rb' =>
          ⌜rb'.x0 = BitVec.ofNat 64 c.length⌝ ∗
          ptsToU32 rb.x0 .full (if c.isEmpty then flagsOld ||| 0x10#32 else flagsOld) ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 0#64) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          ptsTo rb.x1 .full c ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 c.length) (len - c.length) ∗
          fdOwn fd .full { desc with offset := desc.offset + c.length } ∗ fsEntries dqFs entries } := by
  dsimp only
  let fd : BitVec 64 := fdW32.zeroExtend 64
  have hbase := stdio_read_unbuf_generic_sym_ok (onExit := onExit) (pl := pl)
    (dqBufMeta := dqBufMeta) (dqFd := dqFd) (flagsOld := flagsOld) (fdW32 := fdW32) (fBuf := fBuf)
    (Φ := fun rb => rb.x2.toNat = len ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
      desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
      (normalizePath desc.path).isEmpty = false ∧
      entries (normalizePath desc.path) = some (.file content) ∧
      desc.offset + len ≤ MAX_LFS_FILESIZE)
    (P := fun _ => fdOwn fd .full desc ∗ fsEntries dqFs entries)
    (Q := fun rb => ⌜rb.x2.toNat = len⌝ ∗
      fdOwn fd .full { desc with offset := desc.offset + ((content.drop desc.offset).take len).length } ∗ fsEntries dqFs entries)
    (chunk := fun _ => (content.drop desc.offset).take len) hpl
    (fun rb ⟨hlen, _⟩ => by simp [hlen]; omega)
    (fun pc rb rSvc halign ⟨hlen, hfd3, hfdLt, hkind, hread, hpath, hfile, hlfs⟩ _ _ hnr hfd hvlen hvec_va => by
      have hfdEq : (rSvc.x0.truncate 32).zeroExtend 64 = fd := by
        rw [hfd]; change (BitVec.truncate 32 (BitVec.signExtend 64 fdW32)).zeroExtend 64 = fdW32.zeroExtend 64
        congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate, BitVec.signExtend, BitVec.toNat_setWidth, BitVec.toNat_ofInt, BitVec.toInt]
        have hlt := fdW32.isLt; split <;> omega
      have hStep := Reaches.step_sys_readv2_file (onExit := onExit) (pc := pc) (rb := rSvc)
        (fd := fd) (dqFs := dqFs) (dqIov := .full) (desc := desc) (entries := entries) (content := content)
        (b0 := rb.x1) (b1 := fBuf) (l0 := rb.x2.toNat) (l1 := 0)
        halign hnr hfdEq hfd3 hfdLt hkind hread hpath hfile hvlen hvec_va (by omega) (by omega) (by omega) (fun _ => hbufVa)
      rw [hlen] at hStep ⊢
      dsimp only at hStep
      simp only [List.take_zero, List.length_nil, Nat.add_zero, Nat.sub_zero,
        ptsTo_nil, ptsToUninit_zero] at hStep
      refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post (fun pc' => ?_) hStep)
      have hll : len = len := rfl
      exact sepConj_mono Entails.rfl (Entails.trans (pure_sepConj_intro_left hll Entails.rfl) (by sep_perm)))
  refine AbiCallOk.conseq (by dsimp only; omega) (fun rb => ?_) (fun rb rb' => ?_) hbase
  · dsimp only
    refine pure_sepConj_elim_left fun hp => ?_
    have hp' : 0 < rb.x2.toNat ∧ rb.x2.toNat ≤ MAX_RW_COUNT ∧
        (rb.x2.toNat = len ∧ 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds ∧
         desc.kind = .localFile ∧ desc.accMode.canRead = true ∧
         (normalizePath desc.path).isEmpty = false ∧
         entries (normalizePath desc.path) = some (.file content) ∧
         desc.offset + len ≤ MAX_LFS_FILESIZE) := ⟨by omega, by omega, hp⟩
    refine Entails.trans (pure_sepConj_intro_left hp' Entails.rfl) ?_
    rw [hp.1]; sep_perm
  · dsimp only
    refine Entails.trans (by sep_perm : _ ⊢ ⌜rb.x2.toNat = len⌝ ∗ _) (pure_sepConj_elim_left fun hlen => ?_)
    rw [hlen]; sep_perm

/-- Generic error path (`-e` with `1 ≤ e ≤ 4095`, e.g. `-EISDIR = -21`) for buffered single-byte
    `__stdio_read(f, buf, 1)` (`f->buf_size ≠ 0`): executes `SYS_read`, calls `__syscall_ret(-e)`
    storing `errno := e`, sets `f->flags |= F_ERR` (`0x20`), and returns `0`. -/
@[fn_spec "__stdio_read"]
theorem stdio_read_single_err_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqBufMeta dqFd : Dfrac}
    {flagsOld fdW32 oldErr : BitVec 32} {fBuf fBufSize tp : BitVec 64} {e : Nat}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    (hpl : StdioReadPlacement pl)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr VerifiedLibraries.MuslRust.errno_locationAtom.id)
    (hven_errno : pl.veneerAt VerifiedLibraries.MuslRust.syscall_retAtom.id 0x24 = none)
    (hbufsz_pos : fBufSize ≠ 0#64) (he1 : 1 ≤ e) (he2 : e ≤ 4095)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      pc.toNat % 4 = 0 → Φ rb → rb.x2 = 1#64 →
      rSvc.x8 = SYS_READ → rSvc.x0 = fdW32.signExtend 64 →
      rSvc.x1 = fBuf → rSvc.x2 = fBufSize →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rSvc ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rSvc with x0 := -BitVec.ofNat 64 e } ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__stdio_read")
      (stdioReadCtx pl ∗
       CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl)
      { stackNeed := 0x70
        pre := fun rb =>
          ⌜rb.x2 = 1#64 ∧ Φ rb⌝ ∗
          ptsToU32 rb.x0 .full flagsOld ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErr ∗ P rb
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          ptsToU32 rb.x0 .full (flagsOld ||| 0x20#32) ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (BitVec.ofNat 32 e) ∗ Q rb } := by
  obtain ⟨hsym, hsym_sr, _, hvena0⟩ := hpl
  rw [hsym]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only
  refine Reaches.mono_pre (P' := ⌜rb0.x2 = 1#64 ∧ Φ rb0⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hlen1, hΦ⟩ => ?_)
  sym_stack_alloc 0x50
  unfold stdioReadCtx ptsToU32
  sym_steps
  have hcset : (if fBufSize != 0#64 then (1#64 : BitVec 64) else 0#64) = 1#64 := by
    simp [hbufsz_pos]
  sym_branch hcbz
  · sym_steps
    have hcodeSvc := codeAtomLoaded_word_noReloc
      (atom := stdio_readAtom) (pl := pl) (off := 0x9c)
      (hoff_align := by decide) (hoff_bound := by decide +kernel) (hnone := by decide +kernel) (halign_atom := by decide)
    have hwordSvc : Arm64.word32OfBytesLE stdio_readAtom.bytes 0x9c = svc0InstrWord := by decide +kernel
    rw [hwordSvc] at hcodeSvc
    refine Reaches.mono_pre (P' := ⌜(pl.atomAddr stdio_readAtom.id + 0x9c#64).toNat % 4 = 0⌝ ∗
        codeAt (pl.atomAddr stdio_readAtom.id + 0x9c#64) (leBytes32 svc0InstrWord) ∗ _)
      (by
        have hd := Entails.trans (Entails.of_eq (pers_dup (CodeAtomLoaded stdio_readAtom pl)))
          (sepConj_mono Entails.rfl hcodeSvc)
        sep_apply hd; sep_perm)
      (Reaches.pure_left fun hpcAlign => ?_)
    let rSvc : MachineRegs := { rb0 with
      x0 := BitVec.signExtend 64 fdW32
      x1 := fBuf
      x2 := fBufSize
      x3 := rb0.x2 - (if (fBufSize == 0#64) = true then 0#64 else 1#64)
      x8 := 63#64
      x19 := rb0.x0
      x20 := rb0.x1
      x21 := rb0.x2
      x29 := rb0.sp - 0x50#64
      sp := rb0.sp - 0x50#64
      pstate := subPState fBufSize 0#64 }
    have hStepSvc := hsvc _ rb0 rSvc hpcAlign hΦ hlen1 rfl rfl rfl rfl
    refine Reaches.bind (Reaches.mono_pre (by dsimp only [rSvc]; sep_perm) (Reaches.frame _ hStepSvc)) ?_
    intro pc'
    refine Reaches.mono_pre (P' := ⌜pc' = pl.atomAddr stdio_readAtom.id + 0x9c#64 + 4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hpc' => ?_)
    subst hpc'
    have hpcA0 : pl.atomAddr stdio_readAtom.id + 0x9c#64 + 4#64 =
        pl.atomAddr stdio_readAtom.id + 0xa0#64 := by bv_omega
    rw [hpcA0]
    have hSr := (syscall_ret_err_val_sym_ok (onExit := onExit) tp e oldErr hsym_sr hsym_errno hven_errno).mono_ctx
      (by sep_cancel : ((CodeAtomLoaded stdio_readAtom pl ∗
        CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl) ∗
        CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl) ⊢
        (CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl ∗
         CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl))
    have hpSr : 1 ≤ e ∧ e ≤ 4095 ∧ -BitVec.ofNat 64 e = -BitVec.ofNat 64 e := ⟨he1, he2, rfl⟩
    refine Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hpSr Entails.rfl) (by sep_perm)) ?_
    sym_call hSr
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = -1#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    rw [hret]
    sym_steps
    sym_stack_free
    sym_ret
  · exfalso
    have hcset0 : (if (fBufSize == 0#64) = true then (0#64 : BitVec 64) else 1#64) = 1#64 := by
      simp [hbufsz_pos]
    rw [hlen1, hcset0] at hcbz; simp at hcbz

/-- Generic error path (`-e` with `1 ≤ e ≤ 4095`, e.g. `-EISDIR = -21`) for `SYS_readv`
    `__stdio_read(f, buf, len)` (either `f->buf_size ≠ 0 ∧ 2 ≤ len` or `f->buf_size = 0 ∧ 1 ≤ len`):
    calls `__syscall_ret(-e)` storing `errno := e`, sets `f->flags |= F_ERR` (`0x20`), returns `0`. -/
@[fn_spec "__stdio_read"]
theorem stdio_read_readv_err_sym_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {dqBufMeta dqFd : Dfrac}
    {flagsOld fdW32 oldErr : BitVec 32} {fBuf fBufSize tp : BitVec 64} {e : Nat}
    {Φ : MachineRegs → Prop} {P Q : MachineRegs → SepProp}
    (hpl : StdioReadPlacement pl)
    (hsym_errno : pl.symAddr "___errno_location" = pl.atomAddr VerifiedLibraries.MuslRust.errno_locationAtom.id)
    (hven_errno : pl.veneerAt VerifiedLibraries.MuslRust.syscall_retAtom.id 0x24 = none)
    (he1 : 1 ≤ e) (he2 : e ≤ 4095)
    (hsvc : ∀ (pc : BitVec 64) (rb rSvc : MachineRegs),
      let l0 := rb.x2.toNat - (if fBufSize = 0#64 then 0 else 1)
      pc.toNat % 4 = 0 → Φ rb →
      ((fBufSize ≠ 0#64 ∧ 2 ≤ rb.x2.toNat) ∨ (fBufSize = 0#64 ∧ 1 ≤ rb.x2.toNat)) →
      rSvc.x8 = SYS_READV → rSvc.x0 = fdW32.signExtend 64 →
      (rSvc.x2.truncate 32).toNat = 2 → rSvc.x1.toNat + 32 ≤ USER_VA_LIMIT →
      Reaches onExit pc
        (codeAt pc (leBytes32 svc0InstrWord) ∗
          (regsOwn rSvc ∗
            ptsTo rSvc.x1 .full (encodeIovecLens [(rb.x1, l0), (fBuf, fBufSize.toNat)]) ∗ P rb))
        (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
          (regsOwn { rSvc with x0 := -BitVec.ofNat 64 e } ∗
            ptsTo rSvc.x1 .full (encodeIovecLens [(rb.x1, l0), (fBuf, fBufSize.toNat)]) ∗ Q rb))) :
    AbiCallOk onExit (pl.symAddr "__stdio_read")
      (stdioReadCtx pl ∗
       CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl)
      { stackNeed := 0x70
        pre := fun rb =>
          ⌜((fBufSize ≠ 0#64 ∧ 2 ≤ rb.x2.toNat) ∨ (fBufSize = 0#64 ∧ 1 ≤ rb.x2.toNat)) ∧ Φ rb⌝ ∗
          ptsToU32 rb.x0 .full flagsOld ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full oldErr ∗ P rb
        post := fun rb rb' =>
          ⌜rb'.x0 = 0#64⌝ ∗
          ptsToU32 rb.x0 .full (flagsOld ||| 0x20#32) ∗
          ptsTo (rb.x0 + 0x58#64) dqBufMeta (leBytes64 fBuf ++ leBytes64 fBufSize) ∗
          ptsToU32 (rb.x0 + 0x78#64) dqFd fdW32 ∗
          tpidrOwn .discarded tp ∗ ptsToU32 (tp - 0xa4#64) .full (BitVec.ofNat 32 e) ∗ Q rb } := by
  obtain ⟨hsym, hsym_sr, hven50, _⟩ := hpl
  rw [hsym]
  apply AbiCallOk.of_exact_stack; intro rb0 hsp
  dsimp only
  refine Reaches.mono_pre (P' := ⌜(((fBufSize ≠ 0#64 ∧ 2 ≤ rb0.x2.toNat) ∨ (fBufSize = 0#64 ∧ 1 ≤ rb0.x2.toNat)) ∧ Φ rb0)⌝ ∗ _)
    (by sep_perm) (Reaches.pure_left fun ⟨hlenOk, hΦ⟩ => ?_)
  let l0Nat : Nat := rb0.x2.toNat - (if fBufSize = 0#64 then 0 else 1)
  have hl0Bv : rb0.x2 - (if (fBufSize == 0#64) = true then (0#64 : BitVec 64) else 1#64) = BitVec.ofNat 64 l0Nat := by
    apply BitVec.eq_of_toNat_eq
    by_cases h0 : fBufSize = 0#64
    · simp only [l0Nat, h0, beq_self_eq_true, ↓reduceIte, BitVec.sub_zero,
        Nat.sub_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt rb0.x2.isLt]
    · have h2 : 2 ≤ rb0.x2.toNat := by rcases hlenOk with ⟨_, h⟩ | ⟨h', _⟩; exact h; exact absurd h' h0
      simp only [l0Nat, h0, beq_iff_eq, ↓reduceIte, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have hlt := rb0.x2.isLt; omega
  have hl0ToNat : (rb0.x2 - (if (fBufSize == 0#64) = true then (0#64 : BitVec 64) else 1#64)).toNat = l0Nat := by
    rw [hl0Bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := rb0.x2.isLt; dsimp only [l0Nat]; omega)]
  have hl0Ne : rb0.x2 - (if (fBufSize == 0#64) = true then (0#64 : BitVec 64) else 1#64) ≠ 0#64 := by
    intro h0; have h := congrArg BitVec.toNat h0; rw [hl0ToNat] at h
    rcases hlenOk with ⟨hne, h2⟩ | ⟨heq, h1⟩
    · simp [l0Nat, hne] at h; omega
    · simp [l0Nat, heq] at h; omega
  sym_stack_alloc 0x50
  unfold stdioReadCtx ptsToU32
  sym_steps
  sym_branch hcbz
  · exfalso; exact hl0Ne (by simpa [beq_iff_eq] using hcbz)
  · sym_steps
    have hIovJoin :
        (ptsTo (rb0.sp - 80#64 + 48#64) .full (leBytes64 rb0.x1) ∗
         ptsTo (rb0.sp - 80#64 + 16#64 + 16#64 + 8#64 + 16#64) .full
           (leBytes64 (rb0.x2 - (if (fBufSize == 0#64) = true then 0#64 else 1#64)) ++ leBytes64 fBuf) ∗
         ptsTo (rb0.sp - 80#64 + 72#64) .full (leBytes64 fBufSize)) ⊢
        ptsTo (rb0.sp - 80#64 + 48#64) .full (encodeIovecLens [(rb0.x1, l0Nat), (fBuf, fBufSize.toNat)]) := by
      have ha1 : (rb0.sp - 80#64 + 48#64) + BitVec.ofNat 64 (leBytes64 rb0.x1).length =
          rb0.sp - 80#64 + 16#64 + 16#64 + 8#64 + 16#64 := by
        simp only [leBytes64_length]; bv_omega
      have ha2 : (rb0.sp - 80#64 + 48#64) +
          BitVec.ofNat 64 (leBytes64 rb0.x1 ++ (leBytes64 (rb0.x2 - (if (fBufSize == 0#64) = true then 0#64 else 1#64)) ++ leBytes64 fBuf)).length =
          rb0.sp - 80#64 + 72#64 := by
        simp only [List.length_append, leBytes64_length]; bv_omega
      have h1 := ptsTo_append (addr := rb0.sp - 80#64 + 48#64) (dq := .full)
        (bs1 := leBytes64 rb0.x1)
        (bs2 := leBytes64 (rb0.x2 - (if (fBufSize == 0#64) = true then 0#64 else 1#64)) ++ leBytes64 fBuf) (by simp)
      rw [ha1] at h1
      have h2 := ptsTo_append (addr := rb0.sp - 80#64 + 48#64) (dq := .full)
        (bs1 := leBytes64 rb0.x1 ++ (leBytes64 (rb0.x2 - (if (fBufSize == 0#64) = true then 0#64 else 1#64)) ++ leBytes64 fBuf))
        (bs2 := leBytes64 fBufSize) (by simp)
      rw [ha2, iov2_encode_eq, hl0ToNat] at h2
      refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono (Entails.of_eq h1.symm) Entails.rfl) (Entails.of_eq h2.symm))
    refine Reaches.mono_pre (P' := ptsTo (rb0.sp - 80#64 + 48#64) .full (encodeIovecLens [(rb0.x1, l0Nat), (fBuf, fBufSize.toNat)]) ∗ _)
      (by sep_apply hIovJoin; sep_perm)
      (Reaches_ptsTo_va_bound (by simp [encodeIovecLens, leBytes64]) fun hvec_va => ?_)
    have hvec_va' : (rb0.sp - 80#64 + 48#64).toNat + 32 ≤ USER_VA_LIMIT := by
      simpa [encodeIovecLens] using hvec_va
    have hcodeSvc := codeAtomLoaded_word_noReloc
      (atom := stdio_readAtom) (pl := pl) (off := 0x4c)
      (hoff_align := by decide) (hoff_bound := by decide +kernel) (hnone := by decide +kernel) (halign_atom := by decide)
    have hwordSvc : Arm64.word32OfBytesLE stdio_readAtom.bytes 0x4c = svc0InstrWord := by decide +kernel
    rw [hwordSvc] at hcodeSvc
    refine Reaches.mono_pre (P' := ⌜(pl.atomAddr stdio_readAtom.id + 0x4c#64).toNat % 4 = 0⌝ ∗
        codeAt (pl.atomAddr stdio_readAtom.id + 0x4c#64) (leBytes32 svc0InstrWord) ∗ _)
      (by
        have hd := Entails.trans (Entails.of_eq (pers_dup (CodeAtomLoaded stdio_readAtom pl)))
          (sepConj_mono Entails.rfl hcodeSvc)
        sep_apply hd; sep_perm)
      (Reaches.pure_left fun hpcAlign => ?_)
    let rSvc : MachineRegs := { rb0 with
      x0 := BitVec.signExtend 64 fdW32
      x1 := rb0.sp - 80#64 + 48#64
      x2 := 2#64
      x3 := rb0.x2 - (if (fBufSize == 0#64) = true then 0#64 else 1#64)
      x8 := 65#64
      x19 := rb0.x0
      x20 := rb0.x1
      x21 := rb0.x2
      x29 := rb0.sp - 80#64
      sp := rb0.sp - 80#64
      pstate := subPState fBufSize 0#64 }
    have hStepSvc := hsvc _ rb0 rSvc hpcAlign hΦ hlenOk rfl rfl rfl hvec_va'
    refine Reaches.bind (Reaches.mono_pre (by dsimp only [rSvc]; sep_perm) (Reaches.frame _ hStepSvc)) ?_
    intro pc'
    refine Reaches.mono_pre (P' := ⌜pc' = pl.atomAddr stdio_readAtom.id + 0x4c#64 + 4#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hpc' => ?_)
    subst hpc'; dsimp only [rSvc]
    have hpc50 : pl.atomAddr stdio_readAtom.id + 0x4c#64 + 4#64 =
        pl.atomAddr stdio_readAtom.id + 0x50#64 := by bv_omega
    rw [hpc50]
    have hSr := (syscall_ret_err_val_sym_ok (onExit := onExit) tp e oldErr hsym_sr hsym_errno hven_errno).mono_ctx
      (by sep_cancel : ((CodeAtomLoaded stdio_readAtom pl ∗
        CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl) ∗
        CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl) ⊢
        (CodeAtomLoaded VerifiedLibraries.MuslRust.syscall_retAtom pl ∗
         CodeAtomLoaded VerifiedLibraries.MuslRust.errno_locationAtom pl))
    have hpSr : 1 ≤ e ∧ e ≤ 4095 ∧ -BitVec.ofNat 64 e = -BitVec.ofNat 64 e := ⟨he1, he2, rfl⟩
    refine Reaches.mono_pre (Entails.trans (pure_sepConj_intro_left hpSr Entails.rfl) (by sep_perm)) ?_
    sym_call hSr
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = -1#64⌝ ∗ _) (by sep_perm)
      (Reaches.pure_left fun hret => ?_)
    rw [hret]
    sym_steps
    sym_stack_free
    sym_ret

end

end VerifiedLibraries.MuslRust
