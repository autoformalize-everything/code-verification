/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Syscalls.IoSyscalls
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms
import ProofLib.Logic.SyscallsFs

/-!
# Musl Filesystem Syscall Wrappers (`VerifiedLibraries.MuslRust.Proofs.Syscalls.FsSyscalls`)

Placement-generic `AtomSep` specifications for modeled musl filesystem syscall wrappers:
- `open` (`156 B`, calls `__syscall_cp(56, -100, path, flags | O_LARGEFILE, modeArg, 0, 0)`,
  conditionally executes `SYS_fcntl(fd, F_SETFD, FD_CLOEXEC)` when `fd ≥ 0` and `O_CLOEXEC` is set,
  and calls `__syscall_ret`)
- `fcntl` (`376 B`, `F_GETFD`, `F_SETFD`, `F_GETFL` on open local files/dirs and stdio)
- `__fstatat` (`348 B`, discharges `fstatatEmptyPathSpec` on `fd ≥ 0`, `path = ""`,
  `flags = AT_EMPTY_PATH (0x1000)` via `SYS_fstat = 80` + musl `struct stat` copy-out)
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace VerifiedLibraries.MuslRust

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink

/-! ## Private Helpers -/

private theorem reaches_with_svc0_ex {onExit : ProcessOutcome → Prop} {atom : CodeAtom}
    {pl : LinkPlacement} {off : Nat} {pc : BitVec 64} {ctx P : SepProp} {Q : BitVec 64 → SepProp}
    [SepPersistent ctx]
    (hctx : ctx ⊢ CodeAtomLoaded atom pl)
    (hoff_align : off % 4 = 0 := by decide +kernel)
    (hoff_bound : off + 4 ≤ atom.bytes.length := by decide +kernel)
    (hnone : relocSiteAt atom.relocs off = none := by decide +kernel)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide +kernel)
    (hsvc : word32OfBytesLE atom.bytes off = svc0InstrWord := by decide +kernel)
    (hcont : (pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0 →
      Reaches onExit pc (ctx ∗ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) ∗ P) Q) :
    Reaches onExit pc (ctx ∗ P) Q := by
  have hdup : ctx ⊢ ctx ∗ (⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord)) := by
    have h1 := Entails.trans (by sep_perm : ctx ⊢ ctx ∗ ctx) (sepConj_mono Entails.rfl
      (Entails.trans hctx (codeAtomLoaded_word_noReloc hoff_align hoff_bound hnone halign_atom)))
    rwa [hsvc] at h1
  refine Reaches.mono_pre
    (P' := ⌜(pl.atomAddr atom.id + BitVec.ofNat 64 off).toNat % 4 = 0⌝ ∗
      (ctx ∗ codeAt (pl.atomAddr atom.id + BitVec.ofNat 64 off) (leBytes32 svc0InstrWord) ∗ P))
    (Entails.trans (sepConj_mono hdup Entails.rfl) (by sep_perm))
    (Reaches.pure_left hcont)

private theorem sxtw64_eq_signExtend_ex (x : BitVec 64) :
    (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      BitVec.signExtend 64 (x.truncate 32) := by
  bv_solve

private theorem sxtw64_truncate32_ex (x : BitVec 64) :
    BitVec.truncate 32
      (x &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if x.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      x.truncate 32 := by
  bv_solve

private theorem sxtw32_eq_signExtend_ex (w : BitVec 32) :
    (BitVec.zeroExtend 64 w &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
      (if w.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
      BitVec.signExtend 64 w := by
  bv_solve

private theorem readSlice_pair_lo (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 0 = a := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_zero]

private theorem readSlice_pair_hi (a b : BitVec 64) :
    word64OfBytesLE (Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16) 8 = b := by
  have h : Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
    simp [Pure.readSlice, List.take_of_length_le]
  rw [h, word64OfBytesLE_append_leBytes64_eight, Pure.word64OfBytesLE_leBytes64]

private theorem ptsToU64_eq_leBytes64 (a : BitVec 64) (dq : Dfrac) (v : BitVec 64) :
    ptsToU64 a dq v = ptsTo a dq (leBytes64 v) := rfl

private theorem ptsToU32_eq_leBytes32 (a : BitVec 64) (dq : Dfrac) (v : BitVec 32) :
    ptsToU32 a dq v = ptsTo a dq (leBytes32 v) := rfl

private theorem uninit_of_ptsTo_ex {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {bs : List (BitVec 8)} {n : Nat} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsTo addr .full bs ∗ R) (hlen : bs.length = n)
    (h : Reaches onExit pc (ptsToUninit addr n ∗ R) post) : Reaches onExit pc P post := by
  subst hlen
  exact Reaches.bupd_left (Entails.trans hperm
    (Entails.trans (sepConj_mono (ptsTo_uninit_of_full addr bs) Entails.rfl) (bupd_frame_r _ _))) h

private theorem uninit_of_ptsToU64_ex {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU64 addr .full v ∗ R)
    (h : Reaches onExit pc (ptsToUninit addr 8 ∗ R) post) : Reaches onExit pc P post :=
  uninit_of_ptsTo_ex (addr := addr) (bs := leBytes64 v) (n := 8) hperm rfl h

private theorem uninit_of_ptsToU32_ex {onExit : ProcessOutcome → Prop} {pc addr : BitVec 64}
    {v : BitVec 32} {P R : SepProp} {post : BitVec 64 → SepProp}
    (hperm : P ⊢ ptsToU32 addr .full v ∗ R)
    (h : Reaches onExit pc (ptsToUninit addr 4 ∗ R) post) : Reaches onExit pc P post :=
  uninit_of_ptsTo_ex (addr := addr) (bs := leBytes32 v) (n := 4) hperm rfl h

private theorem ptsTo_concat8 (a : BitVec 64) (dq : Dfrac) (b1 b2 : List (BitVec 8))
    (h1 : b1.length = 8) (h2 : 8 + b2.length ≤ 2 ^ 64) :
    ptsTo a dq (b1 ++ b2) = ptsTo a dq b1 ∗ ptsTo (a + 8#64) dq b2 := by
  have h := ptsTo_append (addr := a) (dq := dq) (bs1 := b1) (bs2 := b2) (by omega)
  simpa [h1] using h

private theorem ptsTo_concat4 (a : BitVec 64) (dq : Dfrac) (b1 b2 : List (BitVec 8))
    (h1 : b1.length = 4) (h2 : 4 + b2.length ≤ 2 ^ 64) :
    ptsTo a dq (b1 ++ b2) = ptsTo a dq b1 ∗ ptsTo (a + 4#64) dq b2 := by
  have h := ptsTo_append (addr := a) (dq := dq) (bs1 := b1) (bs2 := b2) (by omega)
  simpa [h1] using h

private theorem ptsToU64_zero_split32 (a : BitVec 64) (dq : Dfrac) :
    ptsToU64 a dq 0#64 = ptsToU32 a dq 0#32 ∗ ptsToU32 (a + 4#64) dq 0#32 := by
  rw [ptsToU64_eq_leBytes64, ptsToU32_eq_leBytes32, ptsToU32_eq_leBytes32]
  have h : leBytes64 0#64 = leBytes32 0#32 ++ leBytes32 0#32 := by decide
  rw [h, ptsTo_concat4 _ _ _ _ (by decide) (by decide)]

private theorem leBytes32_pair_eq_leBytes64 (lo hi : BitVec 32) :
    leBytes32 lo ++ leBytes32 hi = leBytes64 (hi ++ lo) := by
  have h : ∀ k : Fin 8, (leBytes32 lo ++ leBytes32 hi)[k.val]'(by simp [leBytes32]) =
      (leBytes64 (hi ++ lo))[k.val]'(by simp [leBytes64]) := by
    intro ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 =>
      simp only [leBytes32, leBytes64, List.cons_append, List.nil_append, List.getElem_cons_zero,
        List.getElem_cons_succ]
      bv_solve
  apply List.ext_getElem (by simp [leBytes32, leBytes64])
  intro i hi1 hi2
  exact h ⟨i, by simp [leBytes32] at hi1; exact hi1⟩

private theorem encodeGenericStat_chunks (e : FsEntry) :
    let (mode, nlink, sz, blks) := match e with
      | .file bs => (0x81a4#32, 1#32, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 ((bs.length + 511) / 512))
      | .dir     => (0x41ed#32, 2#32, 0#64, 0#64)
    encodeLinuxStat e =
      leBytes64 0#64 ++ (leBytes64 1#64 ++ (leBytes64 (nlink ++ mode) ++ (leBytes64 0#64 ++
      (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 sz ++ ((leBytes32 4096#32 ++ leBytes32 0#32) ++
      (leBytes64 blks ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++
      (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++ leBytes64 0#64)))))))))))))) := by
  have h00 : leBytes32 0#32 ++ leBytes32 0#32 = leBytes64 0#64 := by decide
  have h56 : List.replicate 56 (0#8) =
      leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++ (leBytes64 0#64 ++
      (leBytes64 0#64 ++ (leBytes64 0#64 ++ leBytes64 0#64))))) := by decide
  cases e with
  | file bs =>
    dsimp only [encodeLinuxStat, arm64Abi, AsmCore.encodeGenericStat]
    simp only [List.append_assoc, h56]
    rw [← List.append_assoc (leBytes32 0x81a4#32) (leBytes32 1#32), leBytes32_pair_eq_leBytes64]
    rw [← List.append_assoc (leBytes32 0#32) (leBytes32 0#32), h00]
  | dir =>
    dsimp only [encodeLinuxStat, arm64Abi, AsmCore.encodeGenericStat]
    simp only [List.append_assoc, h56]
    rw [← List.append_assoc (leBytes32 0x41ed#32) (leBytes32 2#32), leBytes32_pair_eq_leBytes64]
    rw [← List.append_assoc (leBytes32 0#32) (leBytes32 0#32), h00]

private theorem ptsTo_encodeLinuxStat_split (a : BitVec 64) (dq : Dfrac) (e : FsEntry) :
    let (mode, nlink, sz, blks) := match e with
      | .file bs => (0x81a4#32, 1#32, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 ((bs.length + 511) / 512))
      | .dir     => (0x41ed#32, 2#32, 0#64, 0#64)
    ptsTo a dq (encodeLinuxStat e) =
      ptsToU64 a dq 0#64 ∗
      ptsToU64 (a + 0x8#64) dq 1#64 ∗
      ptsToU64 (a + 0x10#64) dq (nlink ++ mode) ∗
      ptsToU64 (a + 0x18#64) dq 0#64 ∗
      ptsToU64 (a + 0x20#64) dq 0#64 ∗
      ptsToU64 (a + 0x28#64) dq 0#64 ∗
      ptsToU64 (a + 0x30#64) dq sz ∗
      ptsToU32 (a + 0x38#64) dq 4096#32 ∗
      ptsToU32 (a + 0x3c#64) dq 0#32 ∗
      ptsToU64 (a + 0x40#64) dq blks ∗
      ptsToU64 (a + 0x48#64) dq 0#64 ∗
      ptsToU64 (a + 0x50#64) dq 0#64 ∗
      ptsToU64 (a + 0x58#64) dq 0#64 ∗
      ptsToU64 (a + 0x60#64) dq 0#64 ∗
      ptsToU64 (a + 0x68#64) dq 0#64 ∗
      ptsToU64 (a + 0x70#64) dq 0#64 ∗
      ptsToU64 (a + 0x78#64) dq 0#64 := by
  have s8 : ∀ (k k' : BitVec 64) (b1 b2 : List (BitVec 8)), k + 8#64 = k' →
      b1.length = 8 → 8 + b2.length ≤ 2 ^ 64 →
      ptsTo (a + k) dq (b1 ++ b2) = ptsTo (a + k) dq b1 ∗ ptsTo (a + k') dq b2 :=
    fun k k' b1 b2 hk h1 h2 => by
      rw [ptsTo_concat8 _ _ _ _ h1 h2, BitVec.add_assoc, hk]
  have s4 : ∀ (k k' : BitVec 64) (b1 b2 : List (BitVec 8)), k + 4#64 = k' →
      b1.length = 4 → 4 + b2.length ≤ 2 ^ 64 →
      ptsTo (a + k) dq (b1 ++ b2) = ptsTo (a + k) dq b1 ∗ ptsTo (a + k') dq b2 :=
    fun k k' b1 b2 hk h1 h2 => by
      rw [ptsTo_concat4 _ _ _ _ h1 h2, BitVec.add_assoc, hk]
  have hlen8 : ∀ v : BitVec 64, (leBytes64 v).length = 8 := fun _ => rfl
  have hlen8p : (leBytes32 4096#32 ++ leBytes32 0#32).length = 8 := rfl
  cases e <;> (
    dsimp only
    rw [encodeGenericStat_chunks]; dsimp only
    rw [ptsTo_concat8 a dq _ _ rfl (by simp [hlen8])]
    rw [s8 0x8#64 0x10#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x10#64 0x18#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x18#64 0x20#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x20#64 0x28#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x28#64 0x30#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x30#64 0x38#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x38#64 0x40#64 _ _ (by decide) hlen8p (by simp [hlen8])]
    rw [s4 0x38#64 0x3c#64 _ _ (by decide) rfl (by decide)]
    rw [s8 0x40#64 0x48#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x48#64 0x50#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x50#64 0x58#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x58#64 0x60#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x60#64 0x68#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x68#64 0x70#64 _ _ (by decide) rfl (by simp [hlen8])]
    rw [s8 0x70#64 0x78#64 _ _ (by decide) rfl (by simp [hlen8])]
    simp only [ptsToU64_eq_leBytes64, ptsToU32_eq_leBytes32, sepConj_assoc])

private theorem ptsTo_pair0_split64 (a a8 : BitVec 64) (h8 : a + 8#64 = a8) :
    ptsTo a .full (leBytes64 0#64 ++ leBytes64 0#64) =
      ptsToU64 a .full 0#64 ∗ ptsToU64 a8 .full 0#64 := by
  rw [ptsTo_concat8 a .full (leBytes64 0#64) (leBytes64 0#64) rfl (by decide), h8]
  rfl

private theorem ptsTo_pair0_split64_32 (a a8 a12 : BitVec 64)
    (h8 : a + 8#64 = a8) (h12 : a8 + 4#64 = a12) :
    ptsTo a .full (leBytes64 0#64 ++ leBytes64 0#64) =
      ptsToU64 a .full 0#64 ∗ ptsToU32 a8 .full 0#32 ∗ ptsToU32 a12 .full 0#32 := by
  rw [ptsTo_pair0_split64 a a8 h8, ptsToU64_zero_split32 a8 .full, h12]

private theorem ptsToUninit_128_split (a : BitVec 64) :
    ptsToUninit a 128 =
      ptsToUninit a 8 ∗ ptsToUninit (a + 0x8#64) 8 ∗ ptsToUninit (a + 0x10#64) 8 ∗
      ptsToUninit (a + 0x18#64) 8 ∗ ptsToUninit (a + 0x20#64) 16 ∗ ptsToUninit (a + 0x30#64) 16 ∗
      ptsToUninit (a + 0x40#64) 8 ∗ ptsToUninit (a + 0x48#64) 8 ∗ ptsToUninit (a + 0x50#64) 8 ∗
      ptsToUninit (a + 0x58#64) 8 ∗ ptsToUninit (a + 0x60#64) 8 ∗ ptsToUninit (a + 0x68#64) 8 ∗
      ptsToUninit (a + 0x70#64) 16 := by
  have step : ∀ (k k' : BitVec 64) (m w n : Nat), k + BitVec.ofNat 64 w = k' → m = w + n → m ≤ 128 →
      ptsToUninit (a + k) m = ptsToUninit (a + k) w ∗ ptsToUninit (a + k') n := fun k k' m w n hk hm h => by
    subst hm; rw [ptsToUninit_split (a + k) w n (by omega), BitVec.add_assoc, hk]
  change ptsToUninit a (8 + 120) = _
  rw [ptsToUninit_split a 8 120 (by omega)]
  rw [step 0x8#64 0x10#64 120 8 112 (by decide) rfl (by omega)]
  rw [step 0x10#64 0x18#64 112 8 104 (by decide) rfl (by omega)]
  rw [step 0x18#64 0x20#64 104 8 96 (by decide) rfl (by omega)]
  rw [step 0x20#64 0x30#64 96 16 80 (by decide) rfl (by omega)]
  rw [step 0x30#64 0x40#64 80 16 64 (by decide) rfl (by omega)]
  rw [step 0x40#64 0x48#64 64 8 56 (by decide) rfl (by omega)]
  rw [step 0x48#64 0x50#64 56 8 48 (by decide) rfl (by omega)]
  rw [step 0x50#64 0x58#64 48 8 40 (by decide) rfl (by omega)]
  rw [step 0x58#64 0x60#64 40 8 32 (by decide) rfl (by omega)]
  rw [step 0x60#64 0x68#64 32 8 24 (by decide) rfl (by omega)]
  rw [step 0x68#64 0x70#64 24 8 16 (by decide) rfl (by omega)]

private def muslOpenPost (optFd : Option FdEntry) (rawRet : BitVec 64)
    (flags32 : BitVec 32) (postSys : SepProp) : SepProp :=
  match optFd with
  | some desc =>
    if (rawRet.truncate 32).getLsbD 31 = false ∧ flags32.getLsbD 19 = true then
      fdOwn ((rawRet.truncate 32).zeroExtend 64) .full { desc with cloexec := true } ∗ postSys
    else postSys
  | none => postSys

private theorem readSlice_lo32 (x : BitVec 64) :
    word32OfBytesLE (Pure.readSlice (leBytes64 x) 0 4) 0 = x.truncate 32 := by
  simp only [Pure.readSlice, leBytes64, List.drop_zero, List.take_succ_cons, List.take_zero,
    word32OfBytesLE, List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  bv_solve

private theorem setWidth32_zeroExtend64 (x : BitVec 32) :
    BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  bv_solve

private theorem tr32_mask_7fc000 :
    BitVec.setWidth 32 35958428283158528#64 = 0x7fc000#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

private theorem tr32_mask_ffc07fff :
    BitVec.setWidth 32 18428870412684263423#64 = 0xffc07fff#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

public section

/-! ## 1. `open` (`156 B`) -/

/-- Code atom resource for musl `open`. -/
@[expose] def muslOpenCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded openAtom pl

instance muslOpenCode_persistent (pl : LinkPlacement) : SepPersistent (muslOpenCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded openAtom pl))

/-- Placement obligations for musl `open`. -/
@[expose] def muslOpenPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "open" = pl.atomAddr openAtom.id ∧
  pl.veneerAt openAtom.id 0x64 = none ∧
  pl.veneerAt openAtom.id 0x8c = none

/-- Effective `mode` argument passed by musl `open(path, flags, mode)` to `SYS_openat`. -/
@[expose] def muslOpenModeArg (flags32 mode32 : BitVec 32) : BitVec 64 :=
  if flags32.getLsbD 6 || ((flags32 &&& 0x404000#32) == 0x404000#32) then
    mode32.zeroExtend 64
  else 0#64

/-- Parameterized `__syscall_cp(56, -100, path, sxtw(flags | 0x20000), modeArg, 0, 0)` contract. -/
@[expose] def sccpOpenSpec (sccpStack : Nat) (path : BitVec 64) (flags32 mode32 : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp) : AbiSpec where
  stackNeed := sccpStack
  pre := fun rb =>
    ⌜rb.x0 = 56#64 ∧ rb.x1 = -100#64 ∧ rb.x2 = path ∧
      rb.x3 = BitVec.signExtend 64 (flags32 ||| 0x20000#32) ∧
      rb.x4 = muslOpenModeArg flags32 mode32 ∧
      rb.x5 = 0#64 ∧ rb.x6 = 0#64⌝ ∗
    preSys
  post := fun _ rb' => ⌜rb'.x0 = rawRet⌝ ∗ postSys

#derive_abi_frames sccpOpenSpec

/-- Return value of musl `open` after `__syscall_ret(sxtw(w0_ret))`. -/
@[expose] def muslOpenRetVal (rawRet : BitVec 64) : BitVec 64 :=
  let fd := BitVec.signExtend 64 (rawRet.truncate 32)
  if fd < syscallErrThreshold then fd else -1#64

/-- Contract for musl `open(path, flags, mode)` when `O_CLOEXEC` (`0x80000`) is either clear or
    `rawRet < 0` (no follow-up `F_SETFD` syscall), or when `rawRet ≥ 0` with `O_CLOEXEC` set and
    `fdOwn` is provided in `postSys` (via `optFd`). -/
@[expose] def muslOpenSpec (sccpStack : Nat) (path : BitVec 64) (flags32 mode32 : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (optFd : Option FdEntry := none) : AbiSpec where
  stackNeed := 80 + max sccpStack 32
  pre := fun rb =>
    ⌜rb.x0 = path ∧ rb.x1.truncate 32 = flags32 ∧ rb.x2.truncate 32 = mode32 ∧
      ((rawRet.truncate 32).getLsbD 31 = false → flags32.getLsbD 19 = true →
        ∃ desc, optFd = some desc ∧
          0 < ((rawRet.truncate 32).zeroExtend 64).toNat ∧
          ((rawRet.truncate 32).zeroExtend 64).toNat < 2 ^ 31 ∧
          (desc.kind = .localFile ∨ desc.kind = .localDir))⌝ ∗
    ErrnoOwn ∗
    preSys
  post := fun _ rb' =>
    ⌜rb'.x0 = muslOpenRetVal rawRet⌝ ∗
    ErrnoOwn ∗
    (match optFd with
     | some desc =>
       if (rawRet.truncate 32).getLsbD 31 = false ∧ flags32.getLsbD 19 = true then
         fdOwn ((rawRet.truncate 32).zeroExtend 64) .full { desc with cloexec := true } ∗ postSys
       else postSys
     | none => postSys)

#derive_abi_frames muslOpenSpec

@[fn_spec "open"]
theorem musl_open_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (sccpStack : Nat) (path : BitVec 64) (flags32 mode32 : BitVec 32)
    (preSys : SepProp) (rawRet : BitVec 64) (postSys : SepProp)
    (optFd : Option FdEntry := none)
    (hpl : muslOpenPlacementOk pl)
    (hcode : ctx ⊢ muslOpenCode pl)
    (hcp : AbiCallOk onExit (pl.symAddr "__syscall_cp") ctx
      (sccpOpenSpec sccpStack path flags32 mode32 preSys rawRet
        (match optFd with
         | some desc =>
           if (rawRet.truncate 32).getLsbD 31 = false ∧ flags32.getLsbD 19 = true then
             fdOwn ((rawRet.truncate 32).zeroExtend 64) .full desc ∗ postSys
           else postSys
         | none => postSys)))
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec) :
    AbiCallOk onExit (pl.symAddr "open") ctx
      (muslOpenSpec sccpStack path flags32 mode32 preSys rawRet postSys optFd) := by
  obtain ⟨hsym, hven64, hven8c⟩ := hpl
  unfold muslOpenCode at hcode
  rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslOpenSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0 = path ∧ rb0.x1.truncate 32 = flags32 ∧ rb0.x2.truncate 32 = mode32 ∧
        ((rawRet.truncate 32).getLsbD 31 = false → flags32.getLsbD 19 = true →
          ∃ desc, optFd = some desc ∧
            0 < ((rawRet.truncate 32).zeroExtend 64).toNat ∧
            ((rawRet.truncate 32).zeroExtend 64).toNat < 2 ^ 31 ∧
            (desc.kind = .localFile ∨ desc.kind = .localDir))⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (80 + max sccpStack 32) ∗ ErrnoOwn ∗ preSys))
    (by sep_perm) (Reaches.pure_left fun ⟨hpath, hflags, hmode, hfd_opt⟩ => ?_)
  sym_stack_alloc 80
  sym_steps 6
  have hafter_mode : ∀ (rb_m : MachineRegs) (R_stk : SepProp),
      rb_m.x2 = path →
      rb_m.x19.truncate 32 = flags32 →
      rb_m.x4 = muslOpenModeArg flags32 mode32 →
      rb_m.sp = rb0.sp - 80#64 →
      CalleeSavedPreserved rb0 { rb_m with x19 := rb0.x19, x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } →
      (hRstk : R_stk ⊢ |==> ptsToUninit (rb0.sp - 80#64 + 24#64) 56) →
      Reaches onExit (pl.atomAddr openAtom.id + 0x4c#64)
        (ctx ∗ regsOwn rb_m ∗ StackBelow (rb0.sp - 80#64) (max sccpStack 32) ∗
          ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsToU64 (rb0.sp - 80#64 + 16#64) .full rb0.x19 ∗
          R_stk ∗ ErrnoOwn ∗ preSys)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp (80 + max sccpStack 32) ∗
          ⌜rb'.x0 = muslOpenRetVal rawRet⌝ ∗ ErrnoOwn ∗
          muslOpenPost optFd rawRet flags32 postSys) := by
    intro rb_m R_stk hmx2 hmx19 hmx4 hmsp hmcs hRstk
    sym_steps 6
    have hor_sxtw :
        (BitVec.zeroExtend 64
              (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb_m.x19) ||| 562949953552384#64)) &&&
            BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          (if (BitVec.truncate 32
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 rb_m.x19) ||| 562949953552384#64)).getLsbD 31 = true then
              18446744073709551615#64
            else 0#64) &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
        BitVec.signExtend 64 (flags32 ||| 0x20000#32) := by
      have h32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb_m.x19) ||| 562949953552384#64) =
          flags32 ||| 0x20000#32 := by rw [hmx19]; bv_solve
      rw [h32]; exact sxtw32_eq_signExtend_ex _
    dsimp only [sccpOpenSpec] at hcp
    rw [hor_sxtw, hmx2, hmx4, hmsp]
    sym_call (hcp)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = rawRet⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hret0 => ?_)
    have hret_sxtw :
        (rb_ret.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
          (if rb_ret.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
            ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) =
        BitVec.signExtend 64 (rawRet.truncate 32) := by
      rw [sxtw64_eq_signExtend_ex, hret0]
    sym_steps 1
    rw [hret_sxtw]
    have hfinish : ∀ (rb_f : MachineRegs) (postFin : SepProp),
        rb_f.x3 = BitVec.signExtend 64 (rawRet.truncate 32) →
        rb_f.sp = rb0.sp - 80#64 →
        CalleeSavedPreserved rb0 { rb_f with x19 := rb0.x19, x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } →
        (postFin ⊢ muslOpenPost optFd rawRet flags32 postSys) →
        Reaches onExit (pl.atomAddr openAtom.id + 0x88#64)
          (ctx ∗ regsOwn rb_f ∗ StackBelow (rb0.sp - 80#64) (max sccpStack 32) ∗
            ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
            ptsToU64 (rb0.sp - 80#64 + 16#64) .full rb0.x19 ∗
            R_stk ∗ ErrnoOwn ∗ postFin)
          (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
            regsOwn rb' ∗ StackBelow rb0.sp (80 + max sccpStack 32) ∗
            ⌜rb'.x0 = muslOpenRetVal rawRet⌝ ∗ ErrnoOwn ∗
            muslOpenPost optFd rawRet flags32 postSys) := by
      intro rb_f postFin hfx3 hfsp hfcs hpost
      sym_steps 1
      rw [hfx3, hfsp]
      sym_call (hret)
      refine Reaches.bupd_left
        (Entails.trans (by sep_perm : _ ⊢ R_stk ∗ (postFin ∗ _))
          (Entails.trans (sepConj_mono hRstk (sepConj_mono hpost Entails.rfl)) (bupd_frame_r _ _))) ?_
      sym_steps
      repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
      sym_stack_free
      sym_ret!
    let rb_after_cp : MachineRegs :=
      { rb_ret with
        x3 := BitVec.signExtend 64 (rawRet.truncate 32),
        x19 := rb_m.x19, x20 := rb_m.x20, x21 := rb_m.x21, x22 := rb_m.x22,
        x23 := rb_m.x23, x24 := rb_m.x24, x25 := rb_m.x25, x26 := rb_m.x26,
        x27 := rb_m.x27, x28 := rb_m.x28, x29 := rb_m.x29, sp := rb0.sp - 80#64 }
    have hcs_fin : CalleeSavedPreserved rb0
        { rb_after_cp with x19 := rb0.x19, x29 := rb0.x29, x30 := rb0.x30, sp := rb0.sp } := {
      x19_eq := rfl, x20_eq := hmcs.x20_eq, x21_eq := hmcs.x21_eq, x22_eq := hmcs.x22_eq,
      x23_eq := hmcs.x23_eq, x24_eq := hmcs.x24_eq, x25_eq := hmcs.x25_eq, x26_eq := hmcs.x26_eq,
      x27_eq := hmcs.x27_eq, x28_eq := hmcs.x28_eq, x29_eq := rfl, sp_eq := rfl,
      d8_eq := hcs.d8_eq.trans hmcs.d8_eq, d9_eq := hcs.d9_eq.trans hmcs.d9_eq,
      d10_eq := hcs.d10_eq.trans hmcs.d10_eq, d11_eq := hcs.d11_eq.trans hmcs.d11_eq,
      d12_eq := hcs.d12_eq.trans hmcs.d12_eq, d13_eq := hcs.d13_eq.trans hmcs.d13_eq,
      d14_eq := hcs.d14_eq.trans hmcs.d14_eq, d15_eq := hcs.d15_eq.trans hmcs.d15_eq }
    have hsimd_ret :
        (SimdRegs.mk rb_ret.simd.v0 rb_ret.simd.v1 rb_ret.simd.v2 rb_ret.simd.v3 rb_ret.simd.v4 rb_ret.simd.v5
          rb_ret.simd.v6 rb_ret.simd.v7 rb_ret.simd.v8 rb_ret.simd.v9 rb_ret.simd.v10 rb_ret.simd.v11
          rb_ret.simd.v12 rb_ret.simd.v13 rb_ret.simd.v14 rb_ret.simd.v15 rb_ret.simd.v16 rb_ret.simd.v17
          rb_ret.simd.v18 rb_ret.simd.v19 rb_ret.simd.v20 rb_ret.simd.v21 rb_ret.simd.v22 rb_ret.simd.v23
          rb_ret.simd.v24 rb_ret.simd.v25 rb_ret.simd.v26 rb_ret.simd.v27 rb_ret.simd.v28 rb_ret.simd.v29
          rb_ret.simd.v30 rb_ret.simd.v31) = rb_ret.simd := rfl
    sym_branch hneg
    · -- `rawRet` bit 31 = 1 (error): skip `fcntl`
      have hbit31 : (rawRet.truncate 32).getLsbD 31 = true := by
        rw [hret0] at hneg
        have h := hneg
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h ⊢
        simpa using h
      rw [hsimd_ret]
      cases optFd with
      | none =>
        refine Reaches.mono_pre (by dsimp only [rb_after_cp]; sep_perm)
          (hfinish rb_after_cp postSys rfl rfl hcs_fin Entails.rfl)
      | some desc =>
        simp only [hbit31, Bool.true_eq_false, false_and, ↓reduceIte]
        refine Reaches.mono_pre (by dsimp only [rb_after_cp]; sep_perm)
          (hfinish rb_after_cp postSys rfl rfl hcs_fin
            (by rw [muslOpenPost]; simp only [hbit31, Bool.true_eq_false, false_and, ↓reduceIte]; exact Entails.rfl))
    · -- `rawRet` bit 31 = 0 (non-negative fd)
      have hbit31 : (rawRet.truncate 32).getLsbD 31 = false := by
        rw [hret0] at hneg
        have h := hneg
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth] at h ⊢
        simpa using h
      sym_branch hclo
      · -- `O_CLOEXEC` (bit 19) is clear: skip `fcntl`
        have hbit19 : flags32.getLsbD 19 = false := by
          have : (rb_m.x19.truncate 32).getLsbD 19 = false := by
            simp only [BitVec.truncate, BitVec.getLsbD_setWidth]
            simpa using hclo
          rwa [hmx19] at this
        rw [hsimd_ret]
        cases optFd with
        | none =>
          refine Reaches.mono_pre (by dsimp only [rb_after_cp]; sep_perm)
            (hfinish rb_after_cp postSys rfl rfl hcs_fin Entails.rfl)
        | some desc =>
          simp only [hbit19, Bool.false_eq_true, and_false, ↓reduceIte]
          refine Reaches.mono_pre (by dsimp only [rb_after_cp]; sep_perm)
            (hfinish rb_after_cp postSys rfl rfl hcs_fin
              (by rw [muslOpenPost]; simp only [hbit19, Bool.false_eq_true, and_false, ↓reduceIte]; exact Entails.rfl))
      · -- `O_CLOEXEC` (bit 19) is set: execute `SYS_fcntl(fd, F_SETFD, FD_CLOEXEC)`
        have hbit19 : flags32.getLsbD 19 = true := by
          have : (rb_m.x19.truncate 32).getLsbD 19 = true := by
            simp only [BitVec.truncate, BitVec.getLsbD_setWidth]
            simpa using hclo
          rwa [hmx19] at this
        obtain ⟨desc, hopt, hfd_pos, hfd_lt, hkind⟩ := hfd_opt hbit31 hbit19
        subst hopt
        simp only [hbit31, hbit19, and_self, ↓reduceIte]
        sym_steps 4
        refine Reaches.mono_pre (by sep_perm)
          (reaches_with_svc0_ex (atom := openAtom) (pl := pl) (off := 0x84) hcode (hcont := fun halign => ?_))
        let fd64 : BitVec 64 := (rawRet.truncate 32).zeroExtend 64
        let rb_svc : MachineRegs :=
          { rb_after_cp with
            x0 := BitVec.signExtend 64 (rawRet.truncate 32),
            x1 := 2#64, x2 := 1#64,
            x8 := 25#64 }
        refine Reaches.mono_pre (by sep_perm)
          (Reaches.step_sys_fcntl_setfd_in_ctx
            (ctx := ctx ∗ codeAt (pl.atomAddr openAtom.id + 0x84#64) (leBytes32 svc0InstrWord))
            (rb := rb_svc) (fd := fd64) (desc := desc)
            (R := ctx ∗ StackBelow (rb0.sp - 80#64) (max sccpStack 32) ∗
              ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
              ptsToU64 (rb0.sp - 80#64 + 16#64) .full rb0.x19 ∗
              R_stk ∗ ErrnoOwn ∗ postSys)
            (hcode := sepConj_elim_right _ _)
            (halign := halign)
            (hnr := rfl)
            (hfd := by dsimp only [rb_svc, rb_after_cp, fd64]; bv_solve)
            (hfd_pos := hfd_pos)
            (hfd_lt := hfd_lt)
            (hcmd := rfl)
            (hkind := hkind) ?_)
        have haddr88 : pl.atomAddr openAtom.id + 0x84#64 + 4#64 = pl.atomAddr openAtom.id + 0x88#64 := by bv_omega
        rw [haddr88]
        have hclo_true : ((1#64 &&& 1#64) != 0#64) = true := rfl
        rw [hclo_true]
        refine Reaches.mono_pre (by sep_perm)
          (hfinish { rb_svc with x0 := 0#64 }
            (fdOwn fd64 .full { desc with cloexec := true } ∗ postSys) rfl rfl { hcs_fin with }
            (by rw [muslOpenPost]; simp only [hbit31, hbit19, and_self, ↓reduceIte]; exact Entails.rfl))
  -- Split `ptsToUninit (rb0.sp - 80#64) 80` to handle `[sp + 0x20 .. 0x50]`
  have hstk_mode_zero :
      ptsToUninit (rb0.sp - 80#64 + 24#64) 48 ∗ ptsToU64 (rb0.sp - 80#64 + 72#64) .full rb0.x2 ⊢
      |==> ptsToUninit (rb0.sp - 80#64 + 24#64) 56 := by
    have h := ptsToUninit_split (rb0.sp - 80#64 + 24#64) 48 8 (by omega)
    have ha72 : rb0.sp - 80#64 + 24#64 + 48#64 = rb0.sp - 80#64 + 72#64 := by bv_omega
    rw [ha72] at h
    have hu : ptsToU64 (rb0.sp - 80#64 + 72#64) .full rb0.x2 ⊢ |==> ptsToUninit (rb0.sp - 80#64 + 72#64) 8 :=
      ptsTo_uninit_of_full _ (leBytes64 rb0.x2)
    refine Entails.trans (sepConj_mono Entails.rfl hu)
      (Entails.trans (bupd_frame_l _ _) (bupd_mono (Entails.of_eq h.symm)))
  have hstk_va_uninit : ∀ (a1 a2 a3 : BitVec 64) (b1 b2 : BitVec 32),
      ptsToUninit (rb0.sp - 80#64 + 24#64) 8 ∗
      ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 a1 ++ leBytes64 a2) ∗
      ptsToU64 (rb0.sp - 80#64 + 48#64) .full a3 ∗
      ptsTo (rb0.sp - 80#64 + 56#64) .full (leBytes32 b1 ++ leBytes32 b2) ∗
      ptsToUninit (rb0.sp - 80#64 + 64#64) 8 ∗
      ptsToU64 (rb0.sp - 80#64 + 72#64) .full rb0.x2 ⊢
      |==> ptsToUninit (rb0.sp - 80#64 + 24#64) 56 := by
    intro a1 a2 a3 b1 b2
    have sp_step : ∀ (k k' : BitVec 64) (m a b : Nat), k + BitVec.ofNat 64 a = k' → m = a + b → m ≤ 56 →
        ptsToUninit ((rb0.sp - 80#64) + k) m =
          ptsToUninit ((rb0.sp - 80#64) + k) a ∗ ptsToUninit ((rb0.sp - 80#64) + k') b :=
      fun k k' m a b hk hm h => by
        subst hm; rw [ptsToUninit_split _ a b (by omega), BitVec.add_assoc, hk]
    rw [sp_step 24#64 32#64 56 8 48 (by decide) rfl (by omega)]
    rw [sp_step 32#64 48#64 48 16 32 (by decide) rfl (by omega)]
    rw [sp_step 48#64 56#64 32 8 24 (by decide) rfl (by omega)]
    rw [sp_step 56#64 64#64 24 8 16 (by decide) rfl (by omega)]
    rw [sp_step 64#64 72#64 16 8 8 (by decide) rfl (by omega)]
    have u64 : ∀ p v, ptsToU64 p .full v ⊢ |==> ptsToUninit p 8 := fun p v =>
      ptsTo_uninit_of_full p (leBytes64 v)
    have u16 : ∀ p v1 v2, ptsTo p .full (leBytes64 v1 ++ leBytes64 v2) ⊢ |==> ptsToUninit p 16 := fun p v1 v2 =>
      ptsTo_uninit_of_full p (leBytes64 v1 ++ leBytes64 v2)
    have u8p : ∀ p v1 v2, ptsTo p .full (leBytes32 v1 ++ leBytes32 v2) ⊢ |==> ptsToUninit p 8 := fun p v1 v2 =>
      ptsTo_uninit_of_full p (leBytes32 v1 ++ leBytes32 v2)
    have comb : ∀ {A B C D : SepProp}, (A ⊢ |==> C) → (B ⊢ |==> D) → (A ∗ B ⊢ |==> (C ∗ D)) := fun hA hB =>
      Entails.trans (sepConj_mono hA hB) (Entails.trans (bupd_frame_r _ _)
        (Entails.trans (bupd_mono (bupd_frame_l _ _)) (Entails.of_eq (bupd_trans _))))
    exact comb (bupd_intro _) (comb (u16 _ _ _) (comb (u64 _ _) (comb (u8p _ _ _) (comb (bupd_intro _) (u64 _ _)))))
  have hsub80 : 80 + max sccpStack 32 - 80 = max sccpStack 32 := by omega
  have ha24 : rb0.sp - 80#64 + 16#64 + 8#64 = rb0.sp - 80#64 + 24#64 := by bv_omega
  have ha48 : rb0.sp - 80#64 + 24#64 + 24#64 = rb0.sp - 80#64 + 48#64 := by bv_omega
  have ha56 : rb0.sp - 80#64 + 48#64 + 8#64 = rb0.sp - 80#64 + 56#64 := by bv_omega
  have ha64 : rb0.sp - 80#64 + 56#64 + 8#64 = rb0.sp - 80#64 + 64#64 := by bv_omega
  sym_branch hcreat
  · -- `O_CREAT` (bit 6) set: load mode from `[sp + 0x48]` and store va_list
    have hbit6 : flags32.getLsbD 6 = true := by
      have : (rb0.x1.truncate 32).getLsbD 6 = true := by
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth]; simpa using hcreat
      rwa [hflags] at this
    sym_steps 7
    rw [readSlice_lo32, hsub80, ha24, ha48, ha56, ha64]
    have hmod_arg : BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) = muslOpenModeArg flags32 mode32 := by
      simp [muslOpenModeArg, hbit6, hmode]
    let sp' := rb0.sp - 80#64
    let rb_m1 : MachineRegs := { rb0 with
      x0 := BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551608#64),
      x1 := sp' + 64#64, x2 := rb0.x0, x3 := rb0.sp,
      x4 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2),
      x19 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))),
      x29 := sp', sp := sp' }
    let R_va : SepProp :=
      ptsToUninit (sp' + 24#64) 8 ∗
      ptsTo (sp' + 32#64) .full (leBytes64 rb0.sp ++ leBytes64 rb0.sp) ∗
      ptsToU64 (sp' + 48#64) .full (sp' + 64#64) ∗
      ptsTo (sp' + 56#64) .full (leBytes32 (BitVec.truncate 32 18446744073709551608#64) ++ leBytes32 (BitVec.truncate 32 0#64)) ∗
      ptsToUninit (sp' + 64#64) 8 ∗
      ptsToU64 (sp' + 72#64) .full rb0.x2
    refine Reaches.mono_pre (by simp only [R_va, ptsToU64_eq_leBytes64]; sep_perm)
      (hafter_mode rb_m1 R_va hpath (by dsimp only [rb_m1]; rw [← hflags]; bv_solve) hmod_arg rfl
        (by constructor <;> rfl) (hstk_va_uninit rb0.sp rb0.sp (sp' + 64#64)
          (BitVec.truncate 32 18446744073709551608#64) (BitVec.truncate 32 0#64)))
  · -- `O_CREAT` clear: test `O_TMPFILE` (`0x404000`)
    have hbit6 : flags32.getLsbD 6 = false := by
      have : (rb0.x1.truncate 32).getLsbD 6 = false := by
        simp only [BitVec.truncate, BitVec.getLsbD_setWidth]; simpa using hcreat
      rwa [hflags] at this
    sym_steps 4
    let w0v : BitVec 32 := BitVec.truncate 32
      (BitVec.zeroExtend 64
          (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 35958428283158528#64)) &&&
        18428870412684263423#64)
    have hw0v_eq : w0v = flags32 &&& 0x404000#32 := by
      dsimp only [w0v]
      have h1 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1) &&& 35958428283158528#64) =
          flags32 &&& 0x7fc000#32 := by
        rw [BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_and,
          setWidth32_zeroExtend64, tr32_mask_7fc000, ← BitVec.truncate, hflags]
      rw [h1, BitVec.truncate, BitVec.zeroExtend, BitVec.setWidth_and,
        setWidth32_zeroExtend64, tr32_mask_ffc07fff, BitVec.and_assoc]
      rfl
    sym_branch htmp
    · -- Not `O_TMPFILE`: `x4 = 0`
      rw [hsub80, ha24]
      have hnot_tmp : ((flags32 &&& 0x404000#32) == 0x404000#32) = false := by
        have htmp' : (w0v != 0x404000#32) = true := htmp
        rw [hw0v_eq] at htmp'
        simp only [bne, Bool.not_eq_true'] at htmp'
        exact htmp'
      have hmod_arg : (0#64 : BitVec 64) = muslOpenModeArg flags32 mode32 := by
        unfold muslOpenModeArg; rw [hbit6, hnot_tmp]; rfl
      let sp' := rb0.sp - 80#64
      let rb_m2 : MachineRegs := { rb0 with
        x0 := BitVec.zeroExtend 64 w0v,
        x2 := rb0.x0, x4 := 0#64,
        x19 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))),
        x29 := sp', sp := sp',
        pstate := subPState w0v (BitVec.truncate 32 4210688#64) }
      let R_z : SepProp := ptsToUninit (sp' + 24#64) 48 ∗ ptsToU64 (sp' + 72#64) .full rb0.x2
      refine Reaches.mono_pre (by simp only [R_z, ptsToU64_eq_leBytes64]; sep_perm)
        (hafter_mode rb_m2 R_z hpath (by dsimp only [rb_m2]; rw [← hflags]; bv_solve) hmod_arg rfl
          (by constructor <;> rfl) hstk_mode_zero)
    · -- `O_TMPFILE`: load mode from `[sp + 0x48]`
      have histmp : ((flags32 &&& 0x404000#32) == 0x404000#32) = true := by
        have htmp' : (w0v != 0x404000#32) = false := htmp
        rw [hw0v_eq] at htmp'
        simpa [bne] using htmp'
      sym_steps 7
      rw [readSlice_lo32, hsub80, ha24, ha48, ha56, ha64]
      have hmod_arg : BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2) = muslOpenModeArg flags32 mode32 := by
        simp [muslOpenModeArg, histmp, hmode]
      let sp' := rb0.sp - 80#64
      let rb_m3 : MachineRegs := { rb0 with
        x0 := BitVec.zeroExtend 64 (BitVec.truncate 32 18446744073709551608#64),
        x1 := sp' + 64#64, x2 := rb0.x0, x3 := rb0.sp,
        x4 := BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x2),
        x19 := BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
          BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))),
        x29 := sp', sp := sp',
        pstate := subPState w0v (BitVec.truncate 32 4210688#64) }
      let R_va : SepProp :=
        ptsToUninit (sp' + 24#64) 8 ∗
        ptsTo (sp' + 32#64) .full (leBytes64 rb0.sp ++ leBytes64 rb0.sp) ∗
        ptsToU64 (sp' + 48#64) .full (sp' + 64#64) ∗
        ptsTo (sp' + 56#64) .full (leBytes32 (BitVec.truncate 32 18446744073709551608#64) ++ leBytes32 (BitVec.truncate 32 0#64)) ∗
        ptsToUninit (sp' + 64#64) 8 ∗
        ptsToU64 (sp' + 72#64) .full rb0.x2
      refine Reaches.mono_pre (by simp only [R_va, ptsToU64_eq_leBytes64]; sep_perm)
        (hafter_mode rb_m3 R_va hpath (by dsimp only [rb_m3]; rw [← hflags]; bv_solve) hmod_arg rfl
          (by constructor <;> rfl) (hstk_va_uninit rb0.sp rb0.sp (sp' + 64#64)
            (BitVec.truncate 32 18446744073709551608#64) (BitVec.truncate 32 0#64)))

/-! ## 2. `fcntl` (`376 B`) -/

/-- Code atom resource for musl `fcntl`. -/
@[expose] def muslFcntlCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded fcntlAtom pl

instance muslFcntlCode_persistent (pl : LinkPlacement) : SepPersistent (muslFcntlCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded fcntlAtom pl))

/-- Placement obligations for musl `fcntl` (direct `F_GETFD`/`F_SETFD`/`F_GETFL` paths). -/
@[expose] def muslFcntlPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "fcntl" = pl.atomAddr fcntlAtom.id ∧
  pl.veneerAt fcntlAtom.id 0xac = none

/-- Contract for `fcntl(fd, F_GETFD)` on an open local file or directory (`stackNeed := 112`). -/
@[expose] def muslFcntlGetfdSpec (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
      rb.x1.truncate 32 = F_GETFD_W32 ∧ (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
    ErrnoOwn ∗ fdOwn fd dq desc
  post := fun _ rb' =>
    ⌜rb'.x0 = if desc.cloexec then 1#64 else 0#64⌝ ∗ ErrnoOwn ∗ fdOwn fd dq desc

#derive_abi_frames muslFcntlGetfdSpec

/-- Contract for `fcntl(fd, F_SETFD, arg)` on an open local file or directory (`stackNeed := 112`). -/
@[expose] def muslFcntlSetfdSpec (fd : BitVec 64) (desc : FdEntry) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
      rb.x1.truncate 32 = F_SETFD_W32 ∧ (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
    ErrnoOwn ∗ fdOwn fd .full desc
  post := fun rb rb' =>
    ⌜rb'.x0 = 0#64⌝ ∗ ErrnoOwn ∗ fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 }

#derive_abi_frames muslFcntlSetfdSpec

/-- Contract for `fcntl(fd, F_GETFL)` on an open local file or directory (`stackNeed := 112`). -/
@[expose] def muslFcntlGetflSpec (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry) : AbiSpec where
  stackNeed := 112
  pre := fun rb =>
    ⌜(rb.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
      rb.x1.truncate 32 = AsmCore.F_GETFL_W32 ∧ (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
    ErrnoOwn ∗ fdOwn fd dq desc
  post := fun _ rb' =>
    ⌜rb'.x0 = AsmCore.fdStatusFlags arm64Abi desc⌝ ∗ ErrnoOwn ∗ fdOwn fd dq desc

#derive_abi_frames muslFcntlGetflSpec

private theorem musl_fcntl_direct_path {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx P_sys : SepProp} {Q_sys : SepProp} [SepPersistent ctx]
    (cmd32 : BitVec 32) (hcmd_ne4 : cmd32 ≠ 4#32) (hcmd_ne7 : cmd32 ≠ 7#32)
    (hcmd_ne9 : cmd32 ≠ 9#32) (hcmd_ne1030 : cmd32 ≠ 0x406#32)
    (rawRet : BitVec 64)
    (hcode : ctx ⊢ CodeAtomLoaded fcntlAtom pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec)
    (hvenac : pl.veneerAt fcntlAtom.id 0xac = none)
    (rb0 : MachineRegs) (hsp : rb0.sp.toNat % 16 = 0)
    (hcmd : rb0.x1.truncate 32 = cmd32)
    (hsvc_step : (pl.atomAddr fcntlAtom.id + 0xa8#64).toNat % 4 = 0 →
        ∀ (rb_svc : MachineRegs) (R_frame : SepProp),
      rb_svc.x0 = BitVec.signExtend 64 (rb0.x0.truncate 32) →
      rb_svc.x1 = BitVec.signExtend 64 cmd32 →
      rb_svc.x2 = rb0.x2 →
      rb_svc.x8 = SYS_FCNTL →
      Reaches onExit (pl.atomAddr fcntlAtom.id + 0xac#64)
        (ctx ∗ regsOwn { rb_svc with x0 := rawRet } ∗ Q_sys ∗ R_frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 112 ∗
          ⌜rb'.x0 = if rawRet < syscallErrThreshold then rawRet else -1#64⌝ ∗ ErrnoOwn ∗ Q_sys) →
      Reaches onExit (pl.atomAddr fcntlAtom.id + 0xa8#64)
        (ctx ∗ codeAt (pl.atomAddr fcntlAtom.id + 0xa8#64) (leBytes32 svc0InstrWord) ∗
          regsOwn rb_svc ∗ P_sys ∗ R_frame)
        (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
          regsOwn rb' ∗ StackBelow rb0.sp 112 ∗
          ⌜rb'.x0 = if rawRet < syscallErrThreshold then rawRet else -1#64⌝ ∗ ErrnoOwn ∗ Q_sys)) :
    Reaches onExit (pl.atomAddr fcntlAtom.id)
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 112 ∗ ErrnoOwn ∗ P_sys)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp 112 ∗
        ⌜rb'.x0 = if rawRet < syscallErrThreshold then rawRet else -1#64⌝ ∗ ErrnoOwn ∗ Q_sys) := by
  sym_stack_alloc 80
  sym_steps 15
  sym_branch hb4
  · exfalso; apply hcmd_ne4; rw [← hcmd]; simpa [BitVec.truncate] using hb4
  · sym_steps 1; sym_branch hb7
    · exfalso; apply hcmd_ne7; rw [← hcmd]; simpa [BitVec.truncate] using hb7
    · sym_steps 1; sym_branch hb9
      · exfalso; apply hcmd_ne9; rw [← hcmd]; simpa [BitVec.truncate] using hb9
      · sym_steps 1; sym_branch hb1030
        · -- `cmd ≠ 0x406`: jump to `+0x170` → `+0x9c` → `svc #0`
          sym_steps 5
          refine Reaches.mono_pre (by sep_perm)
            (reaches_with_svc0_ex (atom := fcntlAtom) (pl := pl) (off := 0xa8) hcode (hcont := fun halign => ?_))
          let w1v : BitVec 32 := BitVec.truncate 32
            (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 (BitVec.truncate 32 rb0.x1))
          let rb_svc : MachineRegs := { rb0 with
            x0 := rb0.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
              (if rb0.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
            x1 := BitVec.zeroExtend 64 w1v &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
              (if w1v.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
            x3 := rb0.x2,
            x4 := BitVec.zeroExtend 64 w1v,
            x5 := rb0.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
              (if rb0.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
                ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1),
            x8 := 25#64,
            x29 := rb0.sp - 80#64, sp := rb0.sp - 80#64,
            pstate := subPState w1v (BitVec.truncate 32 1030#64) }
          refine Reaches.mono_pre (by sep_perm)
            (hsvc_step halign rb_svc
              (ptsToUninit (rb0.sp - 80#64 + 16#64 + 24#64 + 8#64 + 8#64 + 8#64) 8 ∗
                ptsTo (rb0.sp - 80#64 + 72#64) .full (leBytes64 rb0.x2) ∗
                ptsTo (rb0.sp - 80#64 + 16#64 + 24#64 + 8#64 + 8#64) .full
                  (leBytes32 (BitVec.truncate 32 18446744073709551608#64) ++ leBytes32 (BitVec.truncate 32 0#64)) ∗
                ptsTo (rb0.sp - 80#64 + 16#64 + 24#64 + 8#64) .full (leBytes64 (rb0.sp - 80#64 + 64#64)) ∗
                ptsTo (rb0.sp - 80#64 + 16#64 + 24#64) .full (leBytes64 rb0.sp) ∗
                ptsToUninit (rb0.sp - 80#64 + 16#64) 16 ∗
                ptsTo (rb0.sp - 80#64 + 32#64) .full (leBytes64 rb0.sp) ∗
                ptsTo (rb0.sp - 80#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
                StackBelow (rb0.sp - 80#64) 32 ∗ ErrnoOwn)
              (sxtw64_eq_signExtend_ex rb0.x0)
              (by
                have hor : w1v = cmd32 := by dsimp only [w1v]; rw [← hcmd]; bv_solve
                dsimp only [rb_svc]; rw [hor]; exact sxtw32_eq_signExtend_ex cmd32)
              rfl rfl ?_)
          sym_call (hret)
          sym_steps
          repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
          sym_stack_free
          sym_ret!
        · exfalso; apply hcmd_ne1030; rw [← hcmd]; simpa [BitVec.truncate] using hb1030

@[fn_spec "fcntl"]
theorem musl_fcntl_getfd_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (hpl : muslFcntlPlacementOk pl)
    (hcode : ctx ⊢ muslFcntlCode pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec) :
    AbiCallOk onExit (pl.symAddr "fcntl") ctx (muslFcntlGetfdSpec fd dq desc) := by
  obtain ⟨hsym, hvenac⟩ := hpl
  unfold muslFcntlCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslFcntlGetfdSpec]
  refine Reaches.mono_pre
    (P' := ⌜(rb0.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
        rb0.x1.truncate 32 = F_GETFD_W32 ∧ (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 112 ∗ ErrnoOwn ∗ fdOwn fd dq desc))
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hpos, hlt, hcmd, hkind⟩ => ?_)
  have hok : (if (if desc.cloexec then 1#64 else 0#64) < syscallErrThreshold then
      (if desc.cloexec then 1#64 else 0#64) else -1#64) = if desc.cloexec then 1#64 else 0#64 := by
    cases desc.cloexec <;> decide
  rw [← hok]
  refine musl_fcntl_direct_path F_GETFD_W32 (by decide) (by decide) (by decide) (by decide)
    (if desc.cloexec then 1#64 else 0#64) hcode hret hvenac rb0 hsp hcmd ?_
  intro halign rb_svc R_frame hx0 hx1 _ hx8 hcont
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_sys_fcntl_getfd_in_ctx
      (ctx := ctx ∗ codeAt (pl.atomAddr fcntlAtom.id + 0xa8#64) (leBytes32 svc0InstrWord))
      (rb := rb_svc) (fd := fd) (dq := dq) (desc := desc) (R := ctx ∗ R_frame)
      (hcode := sepConj_elim_right _ _) (halign := halign) (hnr := hx8)
      (hfd := by rw [hx0]; simpa [BitVec.truncate] using (by rw [← hfd]; bv_solve))
      (hfd_pos := hpos) (hfd_lt := hlt)
      (hcmd := by rw [hx1]; decide) (hkind := hkind) ?_)
  have haddr : pl.atomAddr fcntlAtom.id + 0xa8#64 + 4#64 = pl.atomAddr fcntlAtom.id + 0xac#64 := by bv_omega
  rw [haddr]; exact Reaches.mono_pre (by sep_perm) hcont

@[fn_spec "fcntl"]
theorem musl_fcntl_setfd_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (desc : FdEntry)
    (hpl : muslFcntlPlacementOk pl)
    (hcode : ctx ⊢ muslFcntlCode pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec) :
    AbiCallOk onExit (pl.symAddr "fcntl") ctx (muslFcntlSetfdSpec fd desc) := by
  obtain ⟨hsym, hvenac⟩ := hpl
  unfold muslFcntlCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslFcntlSetfdSpec]
  refine Reaches.mono_pre
    (P' := ⌜(rb0.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
        rb0.x1.truncate 32 = F_SETFD_W32 ∧ (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 112 ∗ ErrnoOwn ∗ fdOwn fd .full desc))
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hpos, hlt, hcmd, hkind⟩ => ?_)
  have hok : (if (0#64 : BitVec 64) < syscallErrThreshold then 0#64 else -1#64) = 0#64 := by decide
  rw [← hok]
  refine musl_fcntl_direct_path F_SETFD_W32 (by decide) (by decide) (by decide) (by decide)
    0#64 hcode hret hvenac rb0 hsp hcmd ?_
  intro halign rb_svc R_frame hx0 hx1 hx2 hx8 hcont
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_sys_fcntl_setfd_in_ctx
      (ctx := ctx ∗ codeAt (pl.atomAddr fcntlAtom.id + 0xa8#64) (leBytes32 svc0InstrWord))
      (rb := rb_svc) (fd := fd) (desc := desc) (R := ctx ∗ R_frame)
      (hcode := sepConj_elim_right _ _) (halign := halign) (hnr := hx8)
      (hfd := by rw [hx0]; simpa [BitVec.truncate] using (by rw [← hfd]; bv_solve))
      (hfd_pos := hpos) (hfd_lt := hlt)
      (hcmd := by rw [hx1]; decide) (hkind := hkind) ?_)
  have haddr : pl.atomAddr fcntlAtom.id + 0xa8#64 + 4#64 = pl.atomAddr fcntlAtom.id + 0xac#64 := by bv_omega
  have hclo_eq : ((rb_svc.x2 &&& 1#64) != 0#64) = ((rb0.x2 &&& 1#64) != 0#64) := by rw [hx2]
  rw [haddr, hclo_eq]; exact Reaches.mono_pre (by sep_perm) hcont

@[fn_spec "fcntl"]
theorem musl_fcntl_getfl_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd : BitVec 64) (dq : Dfrac) (desc : FdEntry)
    (hpl : muslFcntlPlacementOk pl)
    (hcode : ctx ⊢ muslFcntlCode pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetSpec) :
    AbiCallOk onExit (pl.symAddr "fcntl") ctx (muslFcntlGetflSpec fd dq desc) := by
  obtain ⟨hsym, hvenac⟩ := hpl
  unfold muslFcntlCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [muslFcntlGetflSpec]
  refine Reaches.mono_pre
    (P' := ⌜(rb0.x0.truncate 32).zeroExtend 64 = fd ∧ 0 < fd.toNat ∧ fd.toNat < 2 ^ 31 ∧
        rb0.x1.truncate 32 = AsmCore.F_GETFL_W32 ∧ (desc.kind = .localFile ∨ desc.kind = .localDir)⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 112 ∗ ErrnoOwn ∗ fdOwn fd dq desc))
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hpos, hlt, hcmd, hkind⟩ => ?_)
  have hok : (if AsmCore.fdStatusFlags arm64Abi desc < syscallErrThreshold then
      AsmCore.fdStatusFlags arm64Abi desc else -1#64) = AsmCore.fdStatusFlags arm64Abi desc := by
    have hlt_bv : AsmCore.fdStatusFlags arm64Abi desc < syscallErrThreshold := by
      unfold AsmCore.fdStatusFlags arm64Abi syscallErrThreshold
      rcases hkind with h | h <;> rw [h] <;> cases desc.accMode <;> cases desc.append <;> decide
    simp [hlt_bv]
  rw [← hok]
  refine musl_fcntl_direct_path AsmCore.F_GETFL_W32 (by decide) (by decide) (by decide) (by decide)
    (AsmCore.fdStatusFlags arm64Abi desc) hcode hret hvenac rb0 hsp hcmd ?_
  intro halign rb_svc R_frame hx0 hx1 _ hx8 hcont
  refine Reaches.mono_pre (by sep_perm)
    (Reaches.step_sys_fcntl_getfl_in_ctx
      (ctx := ctx ∗ codeAt (pl.atomAddr fcntlAtom.id + 0xa8#64) (leBytes32 svc0InstrWord))
      (rb := rb_svc) (fd := fd) (dq := dq) (desc := desc) (R := ctx ∗ R_frame)
      (hcode := sepConj_elim_right _ _) (halign := halign) (hnr := hx8)
      (hfd := by rw [hx0]; simpa [BitVec.truncate] using (by rw [← hfd]; bv_solve))
      (hfd_lt := hlt)
      (hcmd := by rw [hx1]; decide) (hkind := by rcases hkind with h | h <;> simp [h]) ?_)
  have haddr : pl.atomAddr fcntlAtom.id + 0xa8#64 + 4#64 = pl.atomAddr fcntlAtom.id + 0xac#64 := by bv_omega
  rw [haddr]; exact Reaches.mono_pre (by sep_perm) hcont

/-! ## 3. `__fstatat` (`348 B`, `AT_EMPTY_PATH` / `SYS_fstat` fast path) -/

/-- Code atom resource for musl `__fstatat`. -/
@[expose] def muslFstatatCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded fstatatAtom pl

instance muslFstatatCode_persistent (pl : LinkPlacement) : SepPersistent (muslFstatatCode pl) :=
  inferInstanceAs (SepPersistent (CodeAtomLoaded fstatatAtom pl))

/-- Placement obligations for musl `__fstatat`. -/
@[expose] def muslFstatatPlacementOk (pl : LinkPlacement) : Prop :=
  pl.symAddr "__fstatat" = pl.atomAddr fstatatAtom.id ∧
  pl.veneerAt fstatatAtom.id 0x14c = none

/-- Entry returned by `SYS_fstat` for an open local file or directory descriptor. -/
@[expose] def fstatEntryOf (desc : FdEntry) (entries : FsPath → Option FsEntry) : FsEntry :=
  if desc.kind == .localDir then FsEntry.dir
  else (({ entries := entries } : FsState).files desc.path).getD (.file [])

/-- Discharges `fstatatEmptyPathSpec` for `__fstatat(fd, "", statbuf, 0x1000)` on an open local
    file or directory descriptor (`stackNeed := 240`). -/
@[fn_spec "__fstatat"]
theorem musl_fstatat_empty_path_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fd32 : BitVec 32) (emptyStrAddr statbuf : BitVec 64)
    (dqStr dqFd dqFs : Dfrac) (desc : FdEntry) (entries : FsPath → Option FsEntry)
    (hfd_pos : 0 < (fd32.zeroExtend 64).toNat)
    (hfd_lt : (fd32.zeroExtend 64).toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hpl : muslFstatatPlacementOk pl)
    (hcode : ctx ⊢ muslFstatatCode pl)
    (hret : AbiCallOk onExit (pl.symAddr "__syscall_ret") ctx syscallRetOkSpec) :
    AbiCallOk onExit (pl.symAddr "__fstatat") ctx
      (fstatatEmptyPathSpec 240 fd32 emptyStrAddr statbuf
        (ptsToU8 emptyStrAddr dqStr 0#8 ∗
          fdOwn (fd32.zeroExtend 64) dqFd desc ∗
          fsEntries dqFs entries ∗
          ptsToUninit statbuf 128)
        (fun ret =>
          ⌜ret = 0#64⌝ ∗
          ptsToU8 emptyStrAddr dqStr 0#8 ∗
          fdOwn (fd32.zeroExtend 64) dqFd desc ∗
          fsEntries dqFs entries ∗
          ptsTo statbuf .full (encodeLinuxStat (fstatEntryOf desc entries)))) := by
  obtain ⟨hsym, hven14c⟩ := hpl
  unfold muslFstatatCode at hcode; rw [hsym]
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only [fstatatEmptyPathSpec]
  refine Reaches.mono_pre
    (P' := ⌜rb0.x0.truncate 32 = fd32 ∧ rb0.x1 = emptyStrAddr ∧ rb0.x2 = statbuf ∧ rb0.x3 = 0x1000#64⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp 240 ∗ ptsToU8 emptyStrAddr dqStr 0#8 ∗
        fdOwn (fd32.zeroExtend 64) dqFd desc ∗ fsEntries dqFs entries ∗ ptsToUninit statbuf 128))
    (by sep_perm) (Reaches.pure_left fun ⟨hfd, hstr, hst, hfl⟩ => ?_)
  sym_stack_alloc 208
  sym_steps 5
  rw [hfl, hstr]
  sym_steps! 4
  have hnonneg : (BitVec.truncate 32 rb0.x0).slt 0#32 = false := by
    rw [hfd, BitVec.slt_zero_eq_msb]
    have hlt31 : fd32.toNat < 2 ^ 31 := by
      have := fd32.isLt
      simp only [BitVec.zeroExtend, BitVec.toNat_setWidth] at hfd_lt; omega
    rw [BitVec.msb_eq_decide]; simp; omega
  sym_branch hblt
  · exfalso
    have : BitVec.truncate 32 (rb0.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb0.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)) = fd32 := by
      rw [sxtw64_truncate32_ex, hfd]
    have hlt_neg : (fd32.slt 0#32) = true := by
      rw [this] at hblt; exact hblt
    rw [hfd] at hnonneg; simp [hnonneg] at hlt_neg
  · sym_steps 1
    sym_branch hnz
    sym_steps 3
    let sp' : BitVec 64 := rb0.sp - 208#64
    have hstk_split : ptsToUninit (sp' + 32#64) 176 =
        ptsToUninit (sp' + 32#64) 48 ∗ ptsToUninit (sp' + 80#64) 128 := by
      have h := ptsToUninit_split (sp' + 32#64) 48 128 (by omega)
      have ha80 : sp' + 32#64 + 48#64 = sp' + 80#64 := by bv_omega
      rw [ha80] at h; exact h
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsToUninit (sp' + 32#64) 176 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hstk_split) Entails.rfl) (by sep_perm))) ?_
    refine Reaches.mono_pre (by sep_perm)
      (reaches_with_svc0_ex (atom := fstatatAtom) (pl := pl) (off := 0x3c) hcode (hcont := fun halign => ?_))
    let x0v : BitVec 64 :=
      rb0.x0 &&& BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1) |||
        (if rb0.x0.getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 32 - 1)
    let rb_svc : MachineRegs := { rb0 with
      x0 := x0v, x1 := sp' + 80#64, x2 := sp' + 80#64, x3 := 4096#64,
      x5 := emptyStrAddr, x6 := x0v, x8 := 80#64,
      x19 := rb0.x2, x29 := rb0.sp - 208#64, sp := rb0.sp - 208#64,
      pstate := subPState (BitVec.truncate 32 x0v) (BitVec.truncate 32 0#64) }
    refine Reaches.mono_pre (by sep_perm)
      (Reaches.step_sys_fstat_file_uninit_in_ctx
        (ctx := ctx ∗ codeAt (pl.atomAddr fstatatAtom.id + 0x3c#64) (leBytes32 svc0InstrWord))
        (rb := rb_svc)
        (fd := fd32.zeroExtend 64) (dqFd := dqFd) (dqFs := dqFs) (desc := desc) (entries := entries)
        (R := ctx ∗ StackBelow sp' 32 ∗
          ptsTo sp' .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
          ptsTo (sp' + 16#64) .full (leBytes64 rb0.x19 ++ leBytes64 rb0.x20) ∗
          ptsToUninit (sp' + 32#64) 48 ∗ ptsToU8 emptyStrAddr dqStr 0#8 ∗ ptsToUninit statbuf 128)
        (hcode := sepConj_elim_right _ _) (halign := halign) (hnr := rfl)
        (hfd := by dsimp only [rb_svc, x0v]; rw [sxtw64_truncate32_ex, hfd])
        (hfd_pos := hfd_pos) (hfd_lt := hfd_lt) (hkind := hkind) ?_)
    have haddr40 : pl.atomAddr fstatatAtom.id + 0x3c#64 + 4#64 = pl.atomAddr fstatatAtom.id + 0x40#64 := by bv_omega
    rw [haddr40]
    dsimp only
    sym_steps 1
    sym_branch hne9
    sym_steps 1
    sym_branch hcbnz
    -- Copy 128-byte `encodeLinuxStat entry` from `sp' + 0x50` to `statbuf`
    let entry := fstatEntryOf desc entries
    have hsrc0 := ptsTo_encodeLinuxStat_split (sp' + 80#64) .full entry
    have ha_s : ∀ (k k' : BitVec 64), 80#64 + k = k' → sp' + 80#64 + k = sp' + k' := fun k k' h => by
      rw [BitVec.add_assoc, h]
    rw [ha_s 0x8#64 88#64 (by decide), ha_s 0x10#64 96#64 (by decide),
      ha_s 0x18#64 104#64 (by decide), ha_s 0x20#64 112#64 (by decide),
      ha_s 0x28#64 120#64 (by decide), ha_s 0x30#64 128#64 (by decide),
      ha_s 0x38#64 136#64 (by decide), ha_s 0x3c#64 140#64 (by decide),
      ha_s 0x40#64 144#64 (by decide), ha_s 0x48#64 152#64 (by decide),
      ha_s 0x50#64 160#64 (by decide), ha_s 0x58#64 168#64 (by decide),
      ha_s 0x60#64 176#64 (by decide), ha_s 0x68#64 184#64 (by decide),
      ha_s 0x70#64 192#64 (by decide), ha_s 0x78#64 200#64 (by decide)] at hsrc0
    have hdst := ptsToUninit_128_split statbuf
    have hlen128 : (encodeLinuxStat entry).length = 128 := by
      cases entry <;> simp [encodeLinuxStat, AsmCore.encodeGenericStat, leBytes64, leBytes32]
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (sp' + 80#64) .full (encodeLinuxStat entry) ∗ ptsToUninit statbuf 128 ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hsrc0) (sepConj_mono (Entails.of_eq hdst) Entails.rfl)) (by sep_perm))) ?_
    rw [hst]
    sym_steps 9
    -- Split `ptsTo (statbuf + 0x20#64) .full (leBytes64 0 ++ leBytes64 0)` into `+0x20` and `+0x28`
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (statbuf + 0x20#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq (ptsTo_pair0_split64 _ (statbuf + 0x28#64) (by bv_omega))) Entails.rfl)
          (by sep_perm))) ?_
    sym_steps 5
    -- Split `ptsTo (statbuf + 0x30#64) .full (leBytes64 0 ++ leBytes64 0)` into `+0x30`, `+0x38` (4B), `+0x3c` (4B)
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (statbuf + 0x30#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq (ptsTo_pair0_split64_32 _ (statbuf + 0x38#64) (statbuf + 0x3c#64) (by bv_omega) (by bv_omega))) Entails.rfl)
          (by sep_perm))) ?_
    sym_steps 14
    -- Split `ptsTo (statbuf + 0x70#64) .full (leBytes64 0 ++ leBytes64 0)` into `+0x70` and `+0x78`
    refine Reaches.mono_pre
      (Entails.trans (by sep_perm : _ ⊢ ptsTo (statbuf + 0x70#64) .full (leBytes64 0#64 ++ leBytes64 0#64) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq (ptsTo_pair0_split64 _ (statbuf + 0x78#64) (by bv_omega))) Entails.rfl)
          (by sep_perm))) ?_
    sym_steps 5
    -- Reassemble `ptsTo statbuf .full (encodeLinuxStat entry)` and stack buffer
    have hdst_eq := (ptsTo_encodeLinuxStat_split statbuf .full entry).symm
    have hsrc_eq := hsrc0.symm
    refine Reaches.mono_pre
      (Entails.trans (by simp only [ptsToU64_eq_leBytes64, ptsToU32_eq_leBytes32]; sep_perm : _ ⊢
          (ptsToU64 statbuf .full 0#64 ∗ ptsToU64 (statbuf + 0x8#64) .full 1#64 ∗
           ptsToU64 (statbuf + 0x10#64) .full _ ∗ ptsToU64 (statbuf + 0x18#64) .full 0#64 ∗
           ptsToU64 (statbuf + 0x20#64) .full 0#64 ∗ ptsToU64 (statbuf + 0x28#64) .full 0#64 ∗
           ptsToU64 (statbuf + 0x30#64) .full _ ∗ ptsToU32 (statbuf + 0x38#64) .full 4096#32 ∗
           ptsToU32 (statbuf + 0x3c#64) .full 0#32 ∗ ptsToU64 (statbuf + 0x40#64) .full _ ∗
           ptsToU64 (statbuf + 0x48#64) .full 0#64 ∗ ptsToU64 (statbuf + 0x50#64) .full 0#64 ∗
           ptsToU64 (statbuf + 0x58#64) .full 0#64 ∗ ptsToU64 (statbuf + 0x60#64) .full 0#64 ∗
           ptsToU64 (statbuf + 0x68#64) .full 0#64 ∗ ptsToU64 (statbuf + 0x70#64) .full 0#64 ∗
           ptsToU64 (statbuf + 0x78#64) .full 0#64) ∗
          (ptsToU64 (sp' + 80#64) .full 0#64 ∗ ptsToU64 (sp' + 88#64) .full 1#64 ∗
           ptsToU64 (sp' + 96#64) .full _ ∗ ptsToU64 (sp' + 104#64) .full 0#64 ∗
           ptsToU64 (sp' + 112#64) .full 0#64 ∗ ptsToU64 (sp' + 120#64) .full 0#64 ∗
           ptsToU64 (sp' + 128#64) .full _ ∗ ptsToU32 (sp' + 136#64) .full 4096#32 ∗
           ptsToU32 (sp' + 140#64) .full 0#32 ∗ ptsToU64 (sp' + 144#64) .full _ ∗
           ptsToU64 (sp' + 152#64) .full 0#64 ∗ ptsToU64 (sp' + 160#64) .full 0#64 ∗
           ptsToU64 (sp' + 168#64) .full 0#64 ∗ ptsToU64 (sp' + 176#64) .full 0#64 ∗
           ptsToU64 (sp' + 184#64) .full 0#64 ∗ ptsToU64 (sp' + 192#64) .full 0#64 ∗
           ptsToU64 (sp' + 200#64) .full 0#64) ∗ _)
        (Entails.trans (sepConj_mono (Entails.of_eq hdst_eq)
            (sepConj_mono (Entails.of_eq hsrc_eq) Entails.rfl))
          (by sep_perm))) ?_
    refine uninit_of_ptsTo_ex (addr := sp' + 80#64) (bs := encodeLinuxStat entry) (n := 128)
      (by sep_perm) hlen128 ?_
    refine Reaches.mono_pre (P' := ptsToUninit (sp' + 32#64) 176 ∗ _)
      (by rw [hstk_split]; sep_perm) ?_
    have hcode_s : ctx ∗ codeAt (pl.atomAddr fstatatAtom.id + 0x3c#64) (leBytes32 svc0InstrWord) ∗ ctx ⊢
        CodeAtomLoaded fstatatAtom pl :=
      Entails.trans (sepConj_elim_left _ _) hcode
    sym_call (hret)
    refine Reaches.mono_pre (P' := ⌜rb_ret.x0 = 0#64⌝ ∗ _)
      (by sep_perm) (Reaches.pure_left fun hret0 => ?_)
    sym_steps
    rw [hret0]
    repeat (first | rw [readSlice_pair_lo] | rw [readSlice_pair_hi])
    sym_stack_free
    sym_ret!

end

end VerifiedLibraries.MuslRust
