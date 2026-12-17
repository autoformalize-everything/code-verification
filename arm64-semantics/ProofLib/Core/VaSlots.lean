/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.World
public import ProofLib.Core.VaSlotsCore
public import Arm64.Trusted.Syscalls.Mm.Mmap

/-!
# Virtual-Address Interval-Gap Accounting & Non-OOM Placement (`ProofLib.Core.VaSlots`)

- **Layer / Role**: Internal soundness model (`ProofLib:Core`).
- **Purpose**: AArch64 (`arm64VaSlotConfig`) specialization of the architecture-neutral
  `ProofLib.Core.VaSlotsCore` interval-gap pigeonhole accounting in `[2 ^ 38, 2 ^ 48)`:
  1. **Initial Supply (`freeVaSlotsAt`)**: When all mappings at or above `2 ^ 38` lie inside a
     single stack window of size `≤ 2 * g.slotBytes`, `freeVaSlotsAt g m` provides `g.initSupply`
     initial credits.
  2. **Non-OOM (`ValidMmapAddr`)**: Holding `vaSlotsAt g k` with `0 < k` guarantees a valid
     unmapped page-aligned window `∃ base, ValidMmapAddr m base size` for every page-aligned
     `0 < size ≤ g.maxVmaBytes` (and for `≤ 3 * 2 ^ 31` at `.gib2` when `87380 ≤ k`, or up to
     `g.maxLargeVmaBytes` when `g.largeMmapReserve size ≤ k`).
  3. **Bounded Slot Consumption & Redeemable VMA Tokens**: Standard anonymous `mmap`
     (`≤ g.maxVmaBytes`) consumes `2` VA slots (minting a redeemable `vmaTokenAt g base size`),
     `munmap` redeems `vmaTokenAt` for VA slots, and `mremap` atomically replaces `vmaTokenAt`
     in-place.
-/

public section

set_option autoImplicit false

namespace AtomSep

open Arm64

/-! ## 1. Initial Window Supply (`freeVaSlotsAt`) -/

/-- Initial virtual-address slot supply available from `m` at granularity `g`. -/
noncomputable abbrev freeVaSlotsAt (g : VaGranularity) (m : Memory) : Nat :=
  freeVaSlotsAtCore arm64VaSlotConfig g m

/-- Initial virtual-address slot supply available from `m` at `.gib64`. -/
noncomputable abbrev freeVaSlots (m : Memory) : Nat :=
  freeVaSlotsAt .gib64 m

/-- Whenever every address `≥ 2 ^ 38` outside a single window `[stackBaseNat, stackBaseNat + stackSize)`
    of size `≤ 2 * g.slotBytes` is unmapped in `m`, `m` provides at least `g.initSupply` VA slots. -/
theorem freeVaSlotsAt_ge_initSupply_of_window2 (g : VaGranularity) {m : Memory}
    {stackBaseNat stackSize : Nat}
    (hsize : stackSize ≤ 2 * g.slotBytes)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackBaseNat ∨ stackBaseNat + stackSize ≤ a.toNat) → m.perm a = none) :
    g.initSupply ≤ freeVaSlotsAt g m :=
  freeVaSlotsAtCore_ge_initSupply_of_window2 arm64VaSlotConfig g hsize hunmap

/-- Single-slot-window specialization of `freeVaSlotsAt_ge_initSupply_of_window2`. -/
theorem freeVaSlotsAt_ge_initSupply_of_window (g : VaGranularity) {m : Memory}
    {stackBaseNat stackSize : Nat}
    (hsize : stackSize ≤ g.slotBytes)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackBaseNat ∨ stackBaseNat + stackSize ≤ a.toNat) → m.perm a = none) :
    g.initSupply ≤ freeVaSlotsAt g m :=
  freeVaSlotsAtCore_ge_initSupply_of_window arm64VaSlotConfig g hsize hunmap

/-- `.gib64` specialization (`≥ 3998` VA slots). -/
theorem freeVaSlots_ge_3998_of_window {m : Memory} {stackBaseNat stackSize : Nat}
    (hsize : stackSize ≤ 2 ^ 36)
    (hunmap : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < stackBaseNat ∨ stackBaseNat + stackSize ≤ a.toNat) → m.perm a = none) :
    3998 ≤ freeVaSlots m :=
  freeVaSlotsAt_ge_initSupply_of_window .gib64 hsize hunmap

theorem vaSlotsRel_freeVaSlots_at (g : VaGranularity) (m : Memory) :
    VaSlotsRel m (VaAccount.ofPool g { val := freeVaSlotsAt g m }) :=
  vaSlotsRelCore_freeVaSlots_at arm64VaSlotConfig g m

theorem vaSlotsRel_freeVaSlots (m : Memory) :
    VaSlotsRel m { gib64 := { val := freeVaSlots m } } :=
  vaSlotsRelCore_freeVaSlots arm64VaSlotConfig m

/-! ## 2. Interval-Gap Pigeonhole & `ValidMmapAddr` Non-OOM -/

/-- Holding `vaSlotsAt g k` with `0 < k` guarantees a valid unmapped placement
    (`∃ base, ValidMmapAddr m base size`) for every page-aligned `0 < size ≤ g.maxVmaBytes`. -/
theorem vaSlotsRel_validMmapAddr_exists_at (g : VaGranularity) {m : Memory} {k size : Nat}
    (hk : 0 < k)
    (hr : VaSlotsRel m (VaAccount.ofPool g { val := k }))
    (hpos : 0 < size)
    (hle : size ≤ g.maxVmaBytes)
    (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr m base size :=
  vaSlotsRelCore_validMmapAddr_exists_at arm64VaSlotConfig g hk hr hpos hle halign

/-- Holding `vaSlotsAt .gib2 k` with `87380 ≤ k` guarantees a valid unmapped placement
    (`∃ base, ValidMmapAddr m base size`) for every page-aligned
    `0 < size ≤ 3 * VaGranularity.gib2.slotBytes` (`6 GiB`). -/
theorem vaSlotsRel_validMmapAddr_exists_gib2_triple {m : Memory} {k size : Nat}
    (hk : 87380 ≤ k)
    (hr : VaSlotsRel m (VaAccount.ofPool .gib2 { val := k }))
    (hpos : 0 < size)
    (hle : size ≤ 3 * VaGranularity.gib2.slotBytes)
    (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr m base size :=
  vaSlotsRelCore_validMmapAddr_exists_gib2_triple arm64VaSlotConfig
    (by decide) (by decide) hk hr hpos hle halign

/-- Holding `vaSlotsAt .mib64 k` with `VaGranularity.mib64MedVaReserve ≤ k` (`2,514,600 ≤ k`)
    guarantees a valid unmapped placement (`∃ base, ValidMmapAddr m base size`) for every
    page-aligned `0 < size ≤ VaGranularity.mib64MedMaxVmaBytes` (`256 MiB + 128 KiB`). -/
theorem vaSlotsRel_validMmapAddr_exists_mib64_med {m : Memory} {k size : Nat}
    (hk : VaGranularity.mib64MedVaReserve ≤ k)
    (hr : VaSlotsRel m (VaAccount.ofPool .mib64 { val := k }))
    (hpos : 0 < size)
    (hle : size ≤ VaGranularity.mib64MedMaxVmaBytes)
    (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr m base size :=
  vaSlotsRelCore_validMmapAddr_exists_mib64_med arm64VaSlotConfig
    (by decide) (by decide) hk hr hpos hle halign

/-- Holding `vaSlotsAt .mib64 k` with `VaGranularity.mib64LargeVaReserve ≤ k` (`3,259,200 ≤ k`)
    guarantees a valid unmapped placement (`∃ base, ValidMmapAddr m base size`) for every
    page-aligned `0 < size ≤ VaGranularity.mib64LargeMaxVmaBytes` (`512 MiB + 128 KiB`). -/
theorem vaSlotsRel_validMmapAddr_exists_mib64_large {m : Memory} {k size : Nat}
    (hk : VaGranularity.mib64LargeVaReserve ≤ k)
    (hr : VaSlotsRel m (VaAccount.ofPool .mib64 { val := k }))
    (hpos : 0 < size)
    (hle : size ≤ VaGranularity.mib64LargeMaxVmaBytes)
    (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr m base size :=
  vaSlotsRelCore_validMmapAddr_exists_mib64_large arm64VaSlotConfig
    (by decide) (by decide) hk hr hpos hle halign

/-- Unified granularity-parameterized `ValidMmapAddr` existence lemma covering both standard
    `≤ g.maxVmaBytes` requests (`0 < k`) and `.mib64` multi-slot large requests up to
    `g.maxLargeVmaBytes` (`g.largeMmapReserve size ≤ k`). -/
theorem vaSlotsRel_validMmapAddr_exists_large_at (g : VaGranularity) {m : Memory} {k size : Nat}
    (hk_pos : 0 < k)
    (hk_res : g.largeMmapReserve size ≤ k)
    (hr : VaSlotsRel m (VaAccount.ofPool g { val := k }))
    (hpos : 0 < size)
    (hle : size ≤ g.maxLargeVmaBytes)
    (halign : size % PAGE_SIZE = 0) :
    ∃ base : BitVec 64, ValidMmapAddr m base size :=
  vaSlotsRelCore_validMmapAddr_exists_large_at arm64VaSlotConfig g
    (fun _ => ⟨by decide, by decide⟩) hk_pos hk_res hr hpos hle halign

/-! ## 3. `VaSlotsRel` Combinators & Redeemable `vmaToken` Accounting -/

theorem vaSlotsRel_mono_mem {m m' : Memory} {va : VaAccount}
    (hr : VaSlotsRel m va)
    (h : ∀ a : BitVec 64, m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' va :=
  vaSlotsRelCore_mono_mem hr h

theorem vaSlotsRel_preserve_after_map_at (g : VaGranularity) {m m' : Memory}
    {va : VaAccount} {baseNat size : Nat}
    (hr : VaSlotsRel m ((fragVaSlotsAt g 2).vaSlots • va))
    (hsize : size ≤ g.maxVmaBytes)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < baseNat ∨ baseNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' va :=
  vaSlotsRelCore_preserve_after_map_at g hr hsize hunmap_out

theorem vaSlotsRel_preserve_after_map {m m' : Memory} {va : VaAccount} {baseNat size : Nat}
    (hr : VaSlotsRel m ((fragVaSlots 2).vaSlots • va))
    (hsize : size ≤ 2 ^ 36)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < baseNat ∨ baseNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' va :=
  vaSlotsRelCore_preserve_after_map hr hsize hunmap_out

/-- Mapping `[baseNat, baseNat + size)` with `size ≤ 3 * VaGranularity.gib2.slotBytes` preserves
    framed `VaSlotsRel` when consuming `fragVaSlotsAt .gib2 4`. -/
theorem vaSlotsRel_preserve_after_map3_gib2 {m m' : Memory}
    {va : VaAccount} {baseNat size : Nat}
    (hr : VaSlotsRel m ((fragVaSlotsAt .gib2 4).vaSlots • va))
    (hsize : size ≤ 3 * VaGranularity.gib2.slotBytes)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < baseNat ∨ baseNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' va :=
  vaSlotsRelCore_preserve_after_map3_gib2 hr hsize hunmap_out

/-- Mapping `[baseNat, baseNat + size)` with `size ≤ VaGranularity.mib64MedMaxVmaBytes`
    (`256 MiB + 128 KiB`) preserves framed `VaSlotsRel` when consuming `fragVaSlotsAt .mib64 6`. -/
theorem vaSlotsRel_preserve_after_map_med_mib64 {m m' : Memory}
    {va : VaAccount} {baseNat size : Nat}
    (hr : VaSlotsRel m ((fragVaSlotsAt .mib64 6).vaSlots • va))
    (hsize : size ≤ VaGranularity.mib64MedMaxVmaBytes)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < baseNat ∨ baseNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' va :=
  vaSlotsRelCore_preserve_after_map_med_mib64 hr hsize hunmap_out

/-- Mapping `[baseNat, baseNat + size)` with `size ≤ VaGranularity.mib64LargeMaxVmaBytes`
    (`512 MiB + 128 KiB`) preserves framed `VaSlotsRel` when consuming `fragVaSlotsAt .mib64 10`. -/
theorem vaSlotsRel_preserve_after_map_large_mib64 {m m' : Memory}
    {va : VaAccount} {baseNat size : Nat}
    (hr : VaSlotsRel m ((fragVaSlotsAt .mib64 10).vaSlots • va))
    (hsize : size ≤ VaGranularity.mib64LargeMaxVmaBytes)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < baseNat ∨ baseNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' va :=
  vaSlotsRelCore_preserve_after_map_large_mib64 hr hsize hunmap_out

theorem vaSlotsRel_issue_vmaToken_large_at (g : VaGranularity) {m m' : Memory} {va : VaAccount}
    {base : BitVec 64} {size : Nat}
    (hr : VaSlotsRel m ((fragVaSlotsAt g (vmaTokenSlotCost g size)).vaSlots • va))
    (hpos : 0 < size)
    (hsize : size ≤ g.maxLargeVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < base.toNat ∨ base.toNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVmaTokenAt g base size).vaSlots • va) :=
  vaSlotsRelCore_issue_vmaToken_large_at g hr hpos hsize hnowrap hunmap_out

theorem vaSlotsRel_issue_vmaToken_at (g : VaGranularity) {m m' : Memory} {va : VaAccount}
    {base : BitVec 64} {size : Nat}
    (hr : VaSlotsRel m ((fragVaSlotsAt g 2).vaSlots • va))
    (hpos : 0 < size)
    (hsize : size ≤ g.maxVmaBytes)
    (hnowrap : base.toNat + size ≤ 2 ^ 64)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < base.toNat ∨ base.toNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVmaTokenAt g base size).vaSlots • va) :=
  vaSlotsRelCore_issue_vmaToken_at g hr hpos hsize hnowrap hunmap_out

theorem vaSlotsRel_issue_vmaToken {m m' : Memory} {va : VaAccount}
    {base : BitVec 64} {size : Nat}
    (hr : VaSlotsRel m ((fragVaSlots 2).vaSlots • va))
    (hpos : 0 < size)
    (hsize : size ≤ 2 ^ 36)
    (hnowrap : base.toNat + size ≤ 2 ^ 64)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < base.toNat ∨ base.toNat + size ≤ a.toNat) → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVmaToken base size).vaSlots • va) :=
  vaSlotsRelCore_issue_vmaToken hr hpos hsize hnowrap hunmap_out

theorem vaSlotsRel_redeem_vmaToken_exact_at (g : VaGranularity) {m m' : Memory} {va : VaAccount}
    {addr : BitVec 64} {size : Nat}
    (hr : VaSlotsRel m ((fragVmaTokenAt g addr size).vaSlots • va))
    (hpos : 0 < size)
    (hunmap_in : ∀ a : BitVec 64, (a - addr).toNat < size → m'.perm a = none)
    (hunmap_mono : ∀ a : BitVec 64, m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVaSlotsAt g (vmaTokenSlotCost g size)).vaSlots • va) :=
  vaSlotsRelCore_redeem_vmaToken_exact_at g hr hpos hunmap_in hunmap_mono

theorem vaSlotsRel_redeem_vmaToken_at (g : VaGranularity) {m m' : Memory} {va : VaAccount}
    {addr : BitVec 64} {size : Nat}
    (hr : VaSlotsRel m ((fragVmaTokenAt g addr size).vaSlots • va))
    (hpos : 0 < size)
    (hunmap_in : ∀ a : BitVec 64, (a - addr).toNat < size → m'.perm a = none)
    (hunmap_mono : ∀ a : BitVec 64, m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVaSlotsAt g 2).vaSlots • va) :=
  vaSlotsRelCore_redeem_vmaToken_at g hr hpos hunmap_in hunmap_mono

theorem vaSlotsRel_redeem_vmaToken {m m' : Memory} {va : VaAccount}
    {addr : BitVec 64} {size : Nat}
    (hr : VaSlotsRel m ((fragVmaToken addr size).vaSlots • va))
    (hpos : 0 < size)
    (hunmap_in : ∀ a : BitVec 64, (a - addr).toNat < size → m'.perm a = none)
    (hunmap_mono : ∀ a : BitVec 64, m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVaSlots 2).vaSlots • va) :=
  vaSlotsRelCore_redeem_vmaToken hr hpos hunmap_in hunmap_mono

theorem vaSlotsRel_remap_vmaToken_large_at (g : VaGranularity) {m m' : Memory} {va : VaAccount}
    {oldAddr newBase : BitVec 64} {oldSize newSize kIn kOut : Nat}
    (hr : VaSlotsRel m ((fragVmaTokenAt g oldAddr oldSize).vaSlots • ((fragVaSlotsAt g kIn).vaSlots • va)))
    (hold_pos : 0 < oldSize)
    (hnew_pos : 0 < newSize)
    (hnew_le : newSize ≤ g.maxLargeVmaBytes)
    (hnew_nowrap : newBase.toNat + newSize ≤ 2 ^ 64)
    (hk_bal : kOut + vmaTokenSlotCost g newSize ≤ kIn + vmaTokenSlotCost g oldSize)
    (hunmap_old : ∀ a : BitVec 64,
      (a.toNat < newBase.toNat ∨ newBase.toNat + newSize ≤ a.toNat) →
      (a - oldAddr).toNat < oldSize → m'.perm a = none)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < newBase.toNat ∨ newBase.toNat + newSize ≤ a.toNat) →
      ¬ (a - oldAddr).toNat < oldSize → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVmaTokenAt g newBase newSize).vaSlots • ((fragVaSlotsAt g kOut).vaSlots • va)) :=
  vaSlotsRelCore_remap_vmaToken_large_at g hr hold_pos hnew_pos hnew_le hnew_nowrap hk_bal
    hunmap_old hunmap_out

theorem vaSlotsRel_remap_vmaToken_at (g : VaGranularity) {m m' : Memory} {va : VaAccount}
    {oldAddr newBase : BitVec 64} {oldSize newSize : Nat}
    (hr : VaSlotsRel m ((fragVmaTokenAt g oldAddr oldSize).vaSlots • ((fragVaSlotsAt g 2).vaSlots • va)))
    (hold_pos : 0 < oldSize)
    (hnew_pos : 0 < newSize)
    (hnew_le : newSize ≤ g.maxVmaBytes)
    (hnew_nowrap : newBase.toNat + newSize ≤ 2 ^ 64)
    (hunmap_old : ∀ a : BitVec 64,
      (a.toNat < newBase.toNat ∨ newBase.toNat + newSize ≤ a.toNat) →
      (a - oldAddr).toNat < oldSize → m'.perm a = none)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < newBase.toNat ∨ newBase.toNat + newSize ≤ a.toNat) →
      ¬ (a - oldAddr).toNat < oldSize → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVmaTokenAt g newBase newSize).vaSlots • ((fragVaSlotsAt g 2).vaSlots • va)) :=
  vaSlotsRelCore_remap_vmaToken_at g hr hold_pos hnew_pos hnew_le hnew_nowrap hunmap_old hunmap_out

theorem vaSlotsRel_remap_vmaToken {m m' : Memory} {va : VaAccount}
    {oldAddr newBase : BitVec 64} {oldSize newSize : Nat}
    (hr : VaSlotsRel m ((fragVmaToken oldAddr oldSize).vaSlots • ((fragVaSlots 2).vaSlots • va)))
    (hold_pos : 0 < oldSize)
    (hnew_pos : 0 < newSize)
    (hnew36 : newSize ≤ 2 ^ 36)
    (hnew_nowrap : newBase.toNat + newSize ≤ 2 ^ 64)
    (hunmap_old : ∀ a : BitVec 64,
      (a.toNat < newBase.toNat ∨ newBase.toNat + newSize ≤ a.toNat) →
      (a - oldAddr).toNat < oldSize → m'.perm a = none)
    (hunmap_out : ∀ a : BitVec 64,
      (a.toNat < newBase.toNat ∨ newBase.toNat + newSize ≤ a.toNat) →
      ¬ (a - oldAddr).toNat < oldSize → m.perm a = none → m'.perm a = none) :
    VaSlotsRel m' ((fragVmaToken newBase newSize).vaSlots • ((fragVaSlots 2).vaSlots • va)) :=
  vaSlotsRelCore_remap_vmaToken hr hold_pos hnew_pos hnew36 hnew_nowrap hunmap_old hunmap_out

end AtomSep
