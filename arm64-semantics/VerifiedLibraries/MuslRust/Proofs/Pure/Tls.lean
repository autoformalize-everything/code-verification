/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Pure

/-!
# Pure TLS Layout Arithmetic (`VerifiedLibraries.MuslRust.Proofs.Pure.Tls`)

Pure 64-bit arithmetic lemmas for `MuslRust`'s `static_init_tls` and `__copy_tls` on AArch64
Variant I TLS (`TLS_ABOVE_TP`, `GAP_ABOVE_TP = 16`) with `PT_TLS` (`filesz = 48`, `memsz = 80`,
`align = 8`) fitting inside static `builtin_tls` (`0x140 = 320 ≤ 0x150 = 336` bytes):
1. `static_init_tls` alignment and size calculation when `tdataVaddr` is 8-byte aligned:
   `main_tls.size = 0x50#64`, `main_tls.offset = 0x10#64`, `tls_size = 0x140#64 ≤ 0x150#64`.
2. `__copy_tls` non-overlapping region layout inside `[mem, mem + 0x150)`:
   - `[td, td + 0xc8)`: `struct __pthread` (`200` bytes)
   - `[tp, tp + 0x10)`: `GAP_ABOVE_TP` (`16` bytes, where `tp = td + 0xc8#64`)
   - `[tp + 0x10, tp + 0x60)`: `80`-byte module-1 TLS block (`48` B `.tdata` + `32` B `.tbss`)
   - `[mem + 0x130, mem + 0x140)`: `2`-word DTV (`[1#64, tp + 0x10#64]`), since
     `pad + 0xd8 + 0x50 ≤ 7 + 216 + 80 = 303 < 304 = 0x130`.
3. Universal 8-byte alignment of `tp = copyTlsTp8 mem` (`(copyTlsTp8 mem).toNat % 8 = 0`), proved
   via modular reduction mod `8` (`8 ∣ 2 ^ 64`) without `2 ^ 64` `omega` blowup.

Imports **only** `ProofLib.Pure` (`pure-import-boundary`).
-/

@[expose] public section

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.Pure

/-- Byte size of musl's `builtin_tls` array on AArch64 (`sizeof(builtin_tls) = 0x150 = 336`). -/
def builtinTlsBytes : Nat := 0x150

/-- Byte size of musl's AArch64 `struct __pthread` prefix (`sizeof(struct pthread) = 0xc8 = 200`). -/
def pthreadPrefixBytes : Nat := 0xc8

/-- AArch64 Variant I gap above `TPIDR_EL0` (`GAP_ABOVE_TP = 16`). -/
def tlsGapAboveTp : Nat := 0x10

/-- `PT_TLS` `.tdata` initialized byte length (`p_filesz = 48`). -/
def rustTlsFilesz : Nat := 0x30

/-- `PT_TLS` `.tbss` zero-initialized byte length (`p_memsz - p_filesz = 32`). -/
def rustTlsTbssBytes : Nat := 0x20

/-- `PT_TLS` total thread-local byte length (`p_memsz = 80`). -/
def rustTlsMemsz : Nat := 0x50

/-- Alignment padding `7#64 &&& (-0xc8#64 - mem)` computed by GCC `__copy_tls` for `tls_align = 8`. -/
def copyTlsPad8 (mem : BitVec 64) : BitVec 64 :=
  7#64 &&& (-0xc8#64 - mem)

/-- Thread-descriptor pointer `td = mem + copyTlsPad8 mem` returned by `__copy_tls(mem)`. -/
def copyTlsTd8 (mem : BitVec 64) : BitVec 64 :=
  mem + copyTlsPad8 mem

/-- Thread pointer `tp = td + 0xc8#64` installed in `TPIDR_EL0` by `__init_tp`. -/
def copyTlsTp8 (mem : BitVec 64) : BitVec 64 :=
  copyTlsTd8 mem + 0xc8#64

/-- DTV base address `mem + 0x130#64` computed by `__copy_tls(mem)` for
    `tls_size = 0x140#64`, `tls_cnt = 1#64`. -/
def copyTlsDtv1 (mem : BitVec 64) : BitVec 64 :=
  mem + 0x130#64

theorem copyTlsPad8_toNat_lt (mem : BitVec 64) :
    (copyTlsPad8 mem).toNat < 8 := by
  unfold copyTlsPad8
  rw [BitVec.toNat_and]
  have h7 : (7#64 : BitVec 64).toNat < 2 ^ 3 := by decide
  exact Nat.lt_of_le_of_lt Nat.and_le_left h7

private theorem bv64_add_mod8 (a b : BitVec 64) :
    (a + b).toNat % 8 = (a.toNat % 8 + b.toNat % 8) % 8 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod]

private theorem bv64_sub_mod8 (a b : BitVec 64) :
    (a - b).toNat % 8 = (a.toNat % 8 + 8 - b.toNat % 8) % 8 := by
  have hsum : ((a - b).toNat % 8 + b.toNat % 8) % 8 = a.toNat % 8 := by
    rw [← bv64_add_mod8, BitVec.sub_add_cancel]
  have h1 : (a - b).toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have h3 : b.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

private theorem bv64_neg_mod8 (a : BitVec 64) :
    (-a).toNat % 8 = (8 - a.toNat % 8) % 8 := by
  have h0 : -a = 0#64 - a := (BitVec.zero_sub a).symm
  rw [h0, bv64_sub_mod8]
  simp

private theorem bv64_and7_toNat (x : BitVec 64) :
    (x &&& 7#64).toNat = x.toNat % 8 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 3 - 1) = x.toNat % 2 ^ 3
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 3

private theorem bv64_7_and_toNat (x : BitVec 64) :
    (7#64 &&& x).toNat = x.toNat % 8 := by
  rw [BitVec.and_comm]
  exact bv64_and7_toNat x

/-- `tp = copyTlsTp8 mem` is always 8-byte aligned for every `mem : BitVec 64`. -/
theorem copyTlsTp8_mod8 (mem : BitVec 64) :
    (copyTlsTp8 mem).toNat % 8 = 0 := by
  unfold copyTlsTp8 copyTlsTd8 copyTlsPad8
  rw [bv64_add_mod8, bv64_add_mod8, bv64_7_and_toNat, bv64_sub_mod8]
  have hc8 : (0xc8#64 : BitVec 64).toNat % 8 = 0 := by decide
  have hnc8 : (-0xc8#64 : BitVec 64).toNat % 8 = 0 := by decide
  rw [hc8, hnc8]
  have hr : mem.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

theorem copyTlsTp8_and7 (mem : BitVec 64) :
    copyTlsTp8 mem &&& 7#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and7_toNat, copyTlsTp8_mod8]
  rfl

/-- `static_init_tls` padding calculation when `tdataVaddr` is 8-byte aligned:
    `(-(0x50#64 + tdataVaddr)) &&& (8#64 - 1#64) = 0#64`. -/
theorem staticInitTls_size_pad_zero {tdataVaddr : BitVec 64}
    (halign : tdataVaddr.toNat % 8 = 0) :
    (-(0x50#64 + tdataVaddr)) &&& (8#64 - 1#64) = 0#64 := by
  have h7 : (8#64 : BitVec 64) - 1#64 = 7#64 := by decide
  rw [h7]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and7_toNat, bv64_neg_mod8, bv64_add_mod8, halign]
  have h50 : (0x50#64 : BitVec 64).toNat % 8 = 0 := by decide
  rw [h50]
  decide

/-- `static_init_tls` offset mask calculation when `tdataVaddr` is 8-byte aligned:
    `(tdataVaddr - 0x10#64) &&& (8#64 - 1#64) = 0#64`. -/
theorem staticInitTls_offset_mask_zero {tdataVaddr : BitVec 64}
    (halign : tdataVaddr.toNat % 8 = 0) :
    (tdataVaddr - 0x10#64) &&& (8#64 - 1#64) = 0#64 := by
  have h7 : (8#64 : BitVec 64) - 1#64 = 7#64 := by decide
  rw [h7]
  apply BitVec.eq_of_toNat_eq
  rw [bv64_and7_toNat, bv64_sub_mod8, halign]
  have h10 : (0x10#64 : BitVec 64).toNat % 8 = 0 := by decide
  rw [h10]
  decide

/-- `static_init_tls` total `tls_size` calculation for `(memsz = 0x50, offset = 0x10, align = 8)`:
    `0x140#64 = 320 ≤ 0x150#64 = 336`. -/
theorem staticInitTls_total_size_eq :
    (((0x50#64 : BitVec 64) + 0x10#64) + (8#64 + 0xdf#64)) &&& 0xfffffffffffffff8#64 = 0x140#64 := by
  decide

/-- `__copy_tls` DTV offset calculation `(0x140#64 - 8#64) - (1#64 <<< 3) = 0x130#64`. -/
theorem copyTls_dtv_off_eq :
    ((0x140#64 : BitVec 64) - 8#64) - (1#64 <<< 3) = 0x130#64 := by
  decide

/-- Non-overlapping region bounds inside `[mem, mem + 0x150)` (`336` bytes) for `__copy_tls(mem)`
    with `PT_TLS` (`filesz = 48`, `memsz = 80`, `align = 8`, `tls_size = 0x140`, `tls_cnt = 1`). -/
theorem copyTls_rust_builtin_bounds {mem : BitVec 64}
    (hnoWrap : mem.toNat + builtinTlsBytes ≤ 2 ^ 64) :
    let pad := (copyTlsPad8 mem).toNat
    pad < 8 ∧
    (copyTlsTd8 mem).toNat = mem.toNat + pad ∧
    (copyTlsTp8 mem).toNat = mem.toNat + pad + 0xc8 ∧
    (copyTlsTp8 mem + 0x10#64).toNat = mem.toNat + pad + 0xd8 ∧
    (copyTlsTp8 mem + 0x40#64).toNat = mem.toNat + pad + 0x108 ∧
    pad + 0xd8 + rustTlsMemsz ≤ 0x130 ∧
    (copyTlsDtv1 mem).toNat = mem.toNat + 0x130 ∧
    (copyTlsDtv1 mem + 8#64).toNat = mem.toNat + 0x138 ∧
    0x130 + 16 ≤ builtinTlsBytes := by
  have hpad : (copyTlsPad8 mem).toNat < 8 := copyTlsPad8_toNat_lt mem
  have hb : builtinTlsBytes = 0x150 := rfl
  have hm : rustTlsMemsz = 0x50 := rfl
  have htd : (copyTlsTd8 mem).toNat = mem.toNat + (copyTlsPad8 mem).toNat := by
    unfold copyTlsTd8
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have htp : (copyTlsTp8 mem).toNat = mem.toNat + (copyTlsPad8 mem).toNat + 0xc8 := by
    unfold copyTlsTp8
    have hc8 : (0xc8#64 : BitVec 64).toNat = 0xc8 := by decide
    rw [BitVec.toNat_add, htd, hc8, Nat.mod_eq_of_lt (by omega)]
  have htp10 : (copyTlsTp8 mem + 0x10#64).toNat = mem.toNat + (copyTlsPad8 mem).toNat + 0xd8 := by
    have h10 : (0x10#64 : BitVec 64).toNat = 0x10 := by decide
    rw [BitVec.toNat_add, htp, h10, Nat.mod_eq_of_lt (by omega)]
  have htp40 : (copyTlsTp8 mem + 0x40#64).toNat = mem.toNat + (copyTlsPad8 mem).toNat + 0x108 := by
    have h40 : (0x40#64 : BitVec 64).toNat = 0x40 := by decide
    rw [BitVec.toNat_add, htp, h40, Nat.mod_eq_of_lt (by omega)]
  have hdtv : (copyTlsDtv1 mem).toNat = mem.toNat + 0x130 := by
    unfold copyTlsDtv1
    have h130 : (0x130#64 : BitVec 64).toNat = 0x130 := by decide
    rw [BitVec.toNat_add, h130, Nat.mod_eq_of_lt (by omega)]
  have hdtv8 : (copyTlsDtv1 mem + 8#64).toNat = mem.toNat + 0x138 := by
    have h8 : (8#64 : BitVec 64).toNat = 8 := by decide
    rw [BitVec.toNat_add, hdtv, h8, Nat.mod_eq_of_lt (by omega)]
  exact ⟨hpad, htd, htp, htp10, htp40, by omega, hdtv, hdtv8, by omega⟩

/-- `tp = td + 0xc8` satisfies `tp - 0xa4 = td + 0x24` (`__errno_location`). -/
@[simp] theorem tp_sub_0xa4_eq_td_add_0x24 (td : BitVec 64) :
    (td + 0xc8#64) - 0xa4#64 = td + 0x24#64 := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h : (0xc8#64 : BitVec 64) + -0xa4#64 = 0x24#64 := by decide
  rw [h]

/-! ## Parameterized `PT_TLS` Layout Arithmetic (Arbitrary `p_filesz`, `p_memsz`, `p_align ≥ 8`) -/

/-- Valid ELF `PT_TLS` alignment for musl's 64-bit Variant I TLS path: power of two with
    `8 ≤ align < 2 ^ 64` (so `static_init_tls` takes the `p_align ≥ 8` branch and `align ∣ 2 ^ 64`). -/
def IsTlsAlign (align : Nat) : Prop :=
  8 ≤ align ∧ align < 2 ^ 64 ∧ align &&& (align - 1) = 0

instance instDecidableIsTlsAlign (align : Nat) : Decidable (IsTlsAlign align) := by
  unfold IsTlsAlign; infer_instance

theorem isTlsAlign_8 : IsTlsAlign 8 := by decide
theorem isTlsAlign_16 : IsTlsAlign 16 := by decide
theorem isTlsAlign_32 : IsTlsAlign 32 := by decide
theorem isTlsAlign_64 : IsTlsAlign 64 := by decide

theorem IsTlsAlign.exists_pow2 {align : Nat} (h : IsTlsAlign align) :
    ∃ k : Nat, 3 ≤ k ∧ k < 64 ∧ align = 2 ^ k := by
  rcases h with ⟨hge, hlt, hand⟩
  let k := Nat.log2 align
  have hle_pow : 2 ^ k ≤ align := Nat.log2_self_le (by omega)
  have hlt_pow : align < 2 ^ (k + 1) := Nat.lt_log2_self
  have heq : align = 2 ^ k := by
    apply Classical.byContradiction
    intro hne
    have hpow : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv1 : align / 2 ^ k = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdiv2 : (align - 1) / 2 ^ k = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    have htb : (align &&& (align - 1)).testBit k = true := by
      rw [Nat.testBit_and, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        hdiv1, hdiv2]
      decide
    rw [hand] at htb
    simp at htb
  have hk3 : 3 ≤ k := by
    apply Classical.byContradiction
    intro hk
    have hpow : 2 ^ k ≤ 4 :=
      Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega : k ≤ 2)) (by decide)
    omega
  have hk64 : k < 64 := by
    apply Classical.byContradiction
    intro hk
    have hpow : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨k, hk3, hk64, heq⟩

theorem IsTlsAlign.eight_dvd {align : Nat} (h : IsTlsAlign align) : 8 ∣ align := by
  rcases h.exists_pow2 with ⟨k, hk3, _, rfl⟩
  exact Nat.pow_dvd_pow 2 hk3

theorem IsTlsAlign.dvd_two_pow_64 {align : Nat} (h : IsTlsAlign align) : align ∣ 2 ^ 64 := by
  rcases h.exists_pow2 with ⟨k, _, hk64, rfl⟩
  exact Nat.pow_dvd_pow 2 (by omega)

/-- `main_tls.size` computed by `static_init_tls`:
    `memsz + ((-(memsz + tdataVaddr)) &&& (align - 1))`. -/
def tlsModuleSize (tdataVaddr : BitVec 64) (memsz align : Nat) : BitVec 64 :=
  ((0#64 - (BitVec.ofNat 64 memsz + tdataVaddr)) &&& (BitVec.ofNat 64 align - 1#64)) +
    BitVec.ofNat 64 memsz

/-- `main_tls.offset` computed by `static_init_tls`:
    `0x10 + ((tdataVaddr - 0x10) &&& (align - 1))`. -/
def tlsModuleOffset (tdataVaddr : BitVec 64) (align : Nat) : BitVec 64 :=
  ((tdataVaddr - 0x10#64) &&& (BitVec.ofNat 64 align - 1#64)) + 0x10#64

/-- `__libc.tls_size` computed by `static_init_tls` when `align ≥ 8`:
    `((main_tls.size + main_tls.offset) + (align + 0xdf)) &&& 0xfffffffffffffff8`. -/
def tlsTotalSize (tdataVaddr : BitVec 64) (memsz align : Nat) : BitVec 64 :=
  ((tlsModuleSize tdataVaddr memsz align + tlsModuleOffset tdataVaddr align) +
    (BitVec.ofNat 64 align + 0xdf#64)) &&& 0xfffffffffffffff8#64

/-- Alignment padding `(align - 1) &&& (-0xc8 - mem)` computed by `__copy_tls`. -/
def copyTlsPad (align : Nat) (mem : BitVec 64) : BitVec 64 :=
  (BitVec.ofNat 64 align - 1#64) &&& (-0xc8#64 - mem)

/-- Thread-descriptor pointer `td = mem + copyTlsPad align mem` returned by `__copy_tls(mem)`. -/
def copyTlsTd (align : Nat) (mem : BitVec 64) : BitVec 64 :=
  mem + copyTlsPad align mem

/-- Thread pointer `tp = td + 0xc8#64` installed in `TPIDR_EL0` by `__init_tp`. -/
def copyTlsTp (align : Nat) (mem : BitVec 64) : BitVec 64 :=
  copyTlsTd align mem + 0xc8#64

/-- DTV base address `mem + (totSize - 16)` computed by `__copy_tls(mem)` for `tls_cnt = 1`. -/
def copyTlsDtv (totSize : Nat) (mem : BitVec 64) : BitVec 64 :=
  mem + (BitVec.ofNat 64 totSize - 16#64)

theorem copyTlsPad_8_eq (mem : BitVec 64) : copyTlsPad 8 mem = copyTlsPad8 mem := rfl
theorem copyTlsTd_8_eq (mem : BitVec 64) : copyTlsTd 8 mem = copyTlsTd8 mem := rfl
theorem copyTlsTp_8_eq (mem : BitVec 64) : copyTlsTp 8 mem = copyTlsTp8 mem := rfl
theorem copyTlsDtv_0x140_eq (mem : BitVec 64) : copyTlsDtv 0x140 mem = copyTlsDtv1 mem := rfl

private theorem bv64_add_mod_dvd {d : Nat} (hd : d ∣ 2 ^ 64) (a b : BitVec 64) :
    (a + b).toNat % d = (a.toNat % d + b.toNat % d) % d := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hd, Nat.add_mod]

private theorem bv64_sub_mod_dvd {d : Nat} (hd0 : 0 < d) (hd : d ∣ 2 ^ 64) (a b : BitVec 64) :
    (a - b).toNat % d = (a.toNat % d + d - b.toNat % d) % d := by
  have hsum : ((a - b).toNat % d + b.toNat % d) % d = a.toNat % d := by
    rw [← bv64_add_mod_dvd hd, BitVec.sub_add_cancel]
  have h1 : (a - b).toNat % d < d := Nat.mod_lt _ hd0
  have h2 : a.toNat % d < d := Nat.mod_lt _ hd0
  have h3 : b.toNat % d < d := Nat.mod_lt _ hd0
  by_cases hle : b.toNat % d ≤ a.toNat % d
  · have hrhs : (a.toNat % d + d - b.toNat % d) % d = a.toNat % d - b.toNat % d := by
      rw [show a.toNat % d + d - b.toNat % d = d + (a.toNat % d - b.toNat % d) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    rw [hrhs]
    by_cases hsum_lt : (a - b).toNat % d + b.toNat % d < d
    · rw [Nat.mod_eq_of_lt hsum_lt] at hsum; omega
    · have hge : d ≤ (a - b).toNat % d + b.toNat % d := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hsum; omega
  · have hrhs : (a.toNat % d + d - b.toNat % d) % d = a.toNat % d + d - b.toNat % d :=
      Nat.mod_eq_of_lt (by omega)
    rw [hrhs]
    by_cases hsum_lt : (a - b).toNat % d + b.toNat % d < d
    · rw [Nat.mod_eq_of_lt hsum_lt] at hsum; omega
    · have hge : d ≤ (a - b).toNat % d + b.toNat % d := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)] at hsum; omega

private theorem bv64_and_align_sub_one_toNat {align : Nat} (halign : IsTlsAlign align)
    (x : BitVec 64) :
    (x &&& (BitVec.ofNat 64 align - 1#64)).toNat = x.toNat % align := by
  rcases halign.exists_pow2 with ⟨k, _, hk64, rfl⟩
  have hpow_lt : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk64
  have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hmask : (BitVec.ofNat 64 (2 ^ k) - 1#64).toNat = 2 ^ k - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hpow_lt, Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
      show 2 ^ 64 - 1 + 2 ^ k = 2 ^ 64 + (2 ^ k - 1) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_and, hmask]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat k

private theorem bv64_align_sub_one_and_toNat {align : Nat} (halign : IsTlsAlign align)
    (x : BitVec 64) :
    ((BitVec.ofNat 64 align - 1#64) &&& x).toNat = x.toNat % align := by
  rw [BitVec.and_comm]
  exact bv64_and_align_sub_one_toNat halign x

theorem copyTlsPad_toNat_lt {align : Nat} (halign : IsTlsAlign align) (mem : BitVec 64) :
    (copyTlsPad align mem).toNat < align := by
  unfold copyTlsPad
  rw [bv64_align_sub_one_and_toNat halign]
  exact Nat.mod_lt _ (by have := halign.1; omega)

/-- `tp = copyTlsTp align mem` is always `align`-byte aligned for every `IsTlsAlign align`. -/
theorem copyTlsTp_mod_align {align : Nat} (halign : IsTlsAlign align) (mem : BitVec 64) :
    (copyTlsTp align mem).toNat % align = 0 := by
  have hd : align ∣ 2 ^ 64 := halign.dvd_two_pow_64
  have hd0 : 0 < align := by have := halign.1; omega
  unfold copyTlsTp copyTlsTd copyTlsPad
  rw [bv64_add_mod_dvd hd, bv64_add_mod_dvd hd, bv64_align_sub_one_and_toNat halign,
    bv64_sub_mod_dvd hd0 hd]
  have hneg : (-0xc8#64 : BitVec 64).toNat % align = (align - (0xc8#64 : BitVec 64).toNat % align) % align := by
    have h0 : (-0xc8#64 : BitVec 64) = 0#64 - 0xc8#64 := (BitVec.zero_sub _).symm
    rw [h0, bv64_sub_mod_dvd hd0 hd]
    simp
  rw [hneg]
  have hc8 : (0xc8#64 : BitVec 64).toNat % align < align := Nat.mod_lt _ hd0
  have hm : mem.toNat % align < align := Nat.mod_lt _ hd0
  let c := (0xc8#64 : BitVec 64).toNat % align
  let m := mem.toNat % align
  rw [Nat.mod_mod]
  change ((m + ((align - c) % align + align - m) % align) % align + c) % align = 0
  have hinner : ((align - c) % align + align - m) % align =
      if m + c = 0 then 0 else if m + c ≤ align then align - (m + c) else 2 * align - (m + c) := by
    by_cases hc0 : c = 0
    · rw [hc0, Nat.sub_zero, Nat.mod_self, Nat.zero_add]
      by_cases hm0 : m = 0
      · simp [hm0]
      · simp only [Nat.add_zero, hm0, show m ≤ align by omega, ↓reduceIte]
        exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_of_lt (by omega : align - c < align)]
      by_cases hle : m + c ≤ align
      · simp only [show ¬ (m + c = 0) by omega, hle, ↓reduceIte]
        rw [show align - c + align - m = align + (align - (m + c)) by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      · simp only [show ¬ (m + c = 0) by omega, hle, ↓reduceIte]
        rw [show align - c + align - m = 2 * align - (m + c) by omega]
        exact Nat.mod_eq_of_lt (by omega)
  rw [hinner, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  by_cases h0 : m + c = 0
  · simp only [h0, ↓reduceIte]; rw [show m + 0 + c = 0 by omega]; simp
  · simp only [h0, ↓reduceIte]
    by_cases hle : m + c ≤ align
    · simp only [hle, ↓reduceIte]
      rw [show m + (align - (m + c)) + c = align by omega, Nat.mod_self]
    · simp only [hle, ↓reduceIte]
      rw [show m + (2 * align - (m + c)) + c = 2 * align by omega, Nat.mul_mod_left]

theorem copyTlsTp_mod8 {align : Nat} (halign : IsTlsAlign align) (mem : BitVec 64) :
    (copyTlsTp align mem).toNat % 8 = 0 := by
  have h8 : 8 ∣ align := halign.eight_dvd
  have hmod := copyTlsTp_mod_align halign mem
  have hdvd : align ∣ (copyTlsTp align mem).toNat := Nat.dvd_of_mod_eq_zero hmod
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans h8 hdvd)

/-- Adding any 8-byte-aligned TLS offset (e.g. `0x58#64` or `0x258#64`) to an 8-byte-aligned `tp`
    yields an 8-byte-aligned address. -/
theorem tp_add_tlsTidOff_mod8 {tp tlsTidOff : BitVec 64}
    (htp : tp.toNat % 8 = 0) (hoff : tlsTidOff.toNat % 8 = 0) :
    (tp + tlsTidOff).toNat % 8 = 0 := by
  rw [bv64_add_mod8, htp, hoff]

theorem tlsModuleSize_bounds {tdataVaddr : BitVec 64} {memsz align : Nat}
    (halign : IsTlsAlign align) (hnoWrap : memsz + align < 2 ^ 64) :
    memsz ≤ (tlsModuleSize tdataVaddr memsz align).toNat ∧
    (tlsModuleSize tdataVaddr memsz align).toNat < memsz + align := by
  unfold tlsModuleSize
  have hpad : ((0#64 - (BitVec.ofNat 64 memsz + tdataVaddr)) &&&
      (BitVec.ofNat 64 align - 1#64)).toNat < align := by
    rw [bv64_and_align_sub_one_toNat halign]
    exact Nat.mod_lt _ (by have := halign.1; omega)
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem tlsModuleOffset_bounds {tdataVaddr : BitVec 64} {align : Nat}
    (halign : IsTlsAlign align) (hnoWrap : 0x10 + align < 2 ^ 64) :
    0x10 ≤ (tlsModuleOffset tdataVaddr align).toNat ∧
    (tlsModuleOffset tdataVaddr align).toNat < 0x10 + align := by
  unfold tlsModuleOffset
  have hpad : ((tdataVaddr - 0x10#64) &&& (BitVec.ofNat 64 align - 1#64)).toNat < align := by
    rw [bv64_and_align_sub_one_toNat halign]
    exact Nat.mod_lt _ (by have := halign.1; omega)
  have h10 : (0x10#64 : BitVec 64).toNat = 0x10 := rfl
  rw [BitVec.toNat_add, h10, Nat.mod_eq_of_lt (by omega)]
  omega

theorem tlsModuleSize_eq_of_mod {tdataVaddr : BitVec 64} {memsz align : Nat}
    (halign : IsTlsAlign align) (htv : tdataVaddr.toNat % align = 0)
    (hm : memsz % align = 0) (hm_lt : memsz < 2 ^ 64) :
    tlsModuleSize tdataVaddr memsz align = BitVec.ofNat 64 memsz := by
  unfold tlsModuleSize
  have hpad0 : ((0#64 - (BitVec.ofNat 64 memsz + tdataVaddr)) &&&
      (BitVec.ofNat 64 align - 1#64)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hd := halign.dvd_two_pow_64
    have hd0 : 0 < align := by have := halign.1; omega
    have hm' : (BitVec.ofNat 64 memsz).toNat % align = 0 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm_lt]; exact hm
    rw [bv64_and_align_sub_one_toNat halign, bv64_sub_mod_dvd hd0 hd, bv64_add_mod_dvd hd,
      hm', htv]
    simp
  rw [hpad0, BitVec.zero_add]

theorem tlsModuleOffset_eq_0x10 {tdataVaddr : BitVec 64} {align : Nat}
    (halign : IsTlsAlign align) (hle : align ≤ 16) (htv : tdataVaddr.toNat % align = 0) :
    tlsModuleOffset tdataVaddr align = 0x10#64 := by
  unfold tlsModuleOffset
  have hpad0 : ((tdataVaddr - 0x10#64) &&& (BitVec.ofNat 64 align - 1#64)) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    have hd := halign.dvd_two_pow_64
    have hd0 : 0 < align := by have := halign.1; omega
    have h16 : (0x10#64 : BitVec 64).toNat % align = 0 := by
      rcases halign.exists_pow2 with ⟨k, _, _, hpow⟩
      have hk4 : k ≤ 4 := by
        apply Classical.byContradiction
        intro hgt
        have : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)
        omega
      have hdvd16 : 2 ^ k ∣ 16 := Nat.pow_dvd_pow 2 hk4
      rw [hpow]
      exact Nat.mod_eq_zero_of_dvd hdvd16
    rw [bv64_and_align_sub_one_toNat halign, bv64_sub_mod_dvd hd0 hd, htv, h16]
    simp
  rw [hpad0, BitVec.zero_add]

private theorem bv64_and_neg8_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff8#64).toNat = x.toNat - x.toNat % 8 := by
  have hsh : x &&& 0xfffffffffffffff8#64 = (x >>> 3) <<< 3 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    by_cases h3 : i < 3
    · have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl | rfl <;> simp
    · have hbit : (0xfffffffffffffff8#64 : BitVec 64).getLsbD i = true := by
        have hall : ∀ j < 64, 3 ≤ j → (0xfffffffffffffff8#64 : BitVec 64).getLsbD j = true := by
          decide
        exact hall i hi (by omega)
      simp [hbit, hi, show ¬ (i < 3) from h3, show 3 + (i - 3) = i by omega]
  rw [hsh]
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight]
  have h1 : x.toNat >>> 3 = x.toNat / 8 := Nat.shiftRight_eq_div_pow x.toNat 3
  have h2 : (x.toNat / 8) <<< 3 = (x.toNat / 8) * 8 := Nat.shiftLeft_eq _ 3
  rw [h1, h2, Nat.mod_eq_of_lt (by have := x.isLt; omega)]
  omega

/-- Exact lower/upper bounds on `tlsTotalSize`:
    `200 + align + modOff + modSize + 16 ≤ totSize ≤ 200 + align + modOff + modSize + 23`. -/
theorem tlsTotalSize_bounds {tdataVaddr : BitVec 64} {memsz align : Nat}
    (halign : IsTlsAlign align) (hnoWrap : memsz + 3 * align + 0x100 < 2 ^ 64) :
    let modSize := (tlsModuleSize tdataVaddr memsz align).toNat
    let modOff := (tlsModuleOffset tdataVaddr align).toNat
    let totSize := (tlsTotalSize tdataVaddr memsz align).toNat
    200 + align + modOff + modSize + 16 ≤ totSize ∧
    totSize ≤ 200 + align + modOff + modSize + 23 := by
  have ⟨_, hms_lt⟩ := tlsModuleSize_bounds (tdataVaddr := tdataVaddr) (memsz := memsz) halign (by omega)
  have ⟨_, hmo_lt⟩ := tlsModuleOffset_bounds (tdataVaddr := tdataVaddr) halign (by omega)
  unfold tlsTotalSize
  rw [bv64_and_neg8_toNat]
  have hdf : (0xdf#64 : BitVec 64).toNat = 0xdf := rfl
  have ha_lt : align < 2 ^ 64 := halign.2.1
  have h1 : (tlsModuleSize tdataVaddr memsz align + tlsModuleOffset tdataVaddr align).toNat =
      (tlsModuleSize tdataVaddr memsz align).toNat + (tlsModuleOffset tdataVaddr align).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have h2 : (BitVec.ofNat 64 align + 0xdf#64).toNat = align + 0xdf := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hdf, Nat.mod_eq_of_lt ha_lt,
      Nat.mod_eq_of_lt (by omega)]
  have h3 : ((tlsModuleSize tdataVaddr memsz align + tlsModuleOffset tdataVaddr align) +
      (BitVec.ofNat 64 align + 0xdf#64)).toNat =
      (tlsModuleSize tdataVaddr memsz align).toNat + (tlsModuleOffset tdataVaddr align).toNat +
        (align + 0xdf) := by
    rw [BitVec.toNat_add, h1, h2, Nat.mod_eq_of_lt (by omega)]
  rw [h3]
  have hmod8 : ((tlsModuleSize tdataVaddr memsz align).toNat +
      (tlsModuleOffset tdataVaddr align).toNat + (align + 0xdf)) % 8 < 8 := Nat.mod_lt _ (by decide)
  omega

/-- `__copy_tls` DTV offset calculation `(totSize - 8) - (1 <<< 3) = totSize - 16`. -/
theorem copyTls_dtv_off_param_eq (totSize : Nat) :
    ((BitVec.ofNat 64 totSize - 8#64) - (1#64 <<< 3)) = BitVec.ofNat 64 totSize - 16#64 := by
  have hsh : (1#64 : BitVec 64) <<< 3 = 8#64 := rfl
  rw [hsh, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have h : (-8#64 : BitVec 64) + -8#64 = -16#64 := by decide
  rw [h]

/-- General non-overlapping region bounds inside `[mem, mem + bufLen)` for `__copy_tls(mem)`
    with `tls_cnt = 1` and arbitrary valid `(filesz, modSize, align, modOff, totSize, bufLen)`. -/
theorem copyTls_param_bounds {mem : BitVec 64}
    {filesz modSize align modOff totSize bufLen : Nat}
    (halign : IsTlsAlign align)
    (hfilesz_le : filesz ≤ modSize)
    (htot_ge : 200 + align + modOff + modSize + 16 ≤ totSize)
    (htot_le_buf : totSize ≤ bufLen)
    (htot_lt : totSize < 2 ^ 64)
    (hnoWrap : mem.toNat + bufLen ≤ 2 ^ 64) :
    let pad := (copyTlsPad align mem).toNat
    pad < align ∧
    (copyTlsTd align mem).toNat = mem.toNat + pad ∧
    (copyTlsTp align mem).toNat = mem.toNat + pad + 0xc8 ∧
    (copyTlsTp align mem + BitVec.ofNat 64 modOff).toNat = mem.toNat + pad + 0xc8 + modOff ∧
    (copyTlsTp align mem + BitVec.ofNat 64 (modOff + filesz)).toNat =
      mem.toNat + pad + 0xc8 + modOff + filesz ∧
    pad + 0xc8 + modOff + modSize ≤ totSize - 16 ∧
    (copyTlsDtv totSize mem).toNat = mem.toNat + (totSize - 16) ∧
    (copyTlsDtv totSize mem + 8#64).toNat = mem.toNat + (totSize - 8) ∧
    totSize - 16 + 16 ≤ bufLen := by
  have hpad : (copyTlsPad align mem).toNat < align := copyTlsPad_toNat_lt halign mem
  have htd : (copyTlsTd align mem).toNat = mem.toNat + (copyTlsPad align mem).toNat := by
    unfold copyTlsTd
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  have htp : (copyTlsTp align mem).toNat = mem.toNat + (copyTlsPad align mem).toNat + 0xc8 := by
    unfold copyTlsTp
    have hc8 : (0xc8#64 : BitVec 64).toNat = 0xc8 := rfl
    rw [BitVec.toNat_add, htd, hc8, Nat.mod_eq_of_lt (by omega)]
  have htpOff : (copyTlsTp align mem + BitVec.ofNat 64 modOff).toNat =
      mem.toNat + (copyTlsPad align mem).toNat + 0xc8 + modOff := by
    rw [BitVec.toNat_add, htp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have htpFilesz : (copyTlsTp align mem + BitVec.ofNat 64 (modOff + filesz)).toNat =
      mem.toNat + (copyTlsPad align mem).toNat + 0xc8 + modOff + filesz := by
    rw [BitVec.toNat_add, htp, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hdtvOff : (BitVec.ofNat 64 totSize - 16#64).toNat = totSize - 16 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by decide : 16 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : totSize < 2 ^ 64),
      show 2 ^ 64 - 16 + totSize = 2 ^ 64 + (totSize - 16) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  have hdtv : (copyTlsDtv totSize mem).toNat = mem.toNat + (totSize - 16) := by
    unfold copyTlsDtv
    rw [BitVec.toNat_add, hdtvOff, Nat.mod_eq_of_lt (by omega)]
  have hdtv8 : (copyTlsDtv totSize mem + 8#64).toNat = mem.toNat + (totSize - 8) := by
    have h8 : (8#64 : BitVec 64).toNat = 8 := rfl
    rw [BitVec.toNat_add, hdtv, h8, Nat.mod_eq_of_lt (by omega)]
    omega
  exact ⟨hpad, htd, htp, htpOff, htpFilesz, by omega, hdtv, hdtv8, by omega⟩

end VerifiedLibraries.MuslRust.Pure
end
