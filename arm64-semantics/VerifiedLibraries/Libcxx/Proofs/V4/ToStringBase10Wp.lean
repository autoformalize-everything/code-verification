/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Generated.Base10U32Decomp
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat

import ProofLib.BV.Solve
import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers

/-!
# ProofLib V4 `Shallow` Body WP Proof for `std::__1::__itoa::__base_10_u32`

Proves the complete `wpFnTerm` body theorem `base10U32_wpFnTerm` for `base10U32_l1`
(`std_1_itoa_base_10_u32Atom`, 237 insns, leaf, `stackNeed = 0`, 10 loop-free digit-count
branches over the 200-byte `.rodata` lookup table `std_1_itoa_digits_base_10Atom`), using a
2-origin `Shallow` `MemState` (`origin 0`: 10-byte mutable output buffer; `origin 1`:
read-only `.discarded` `__digits_base_10` table).
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.Base10U32Decomp

/-! ## 1. Rodata Digit Table Correspondence -/

public section

/-- The carved `.rodata` atom `std_1_itoa_digits_base_10Atom` equals `Pure.digitsBase10Table`. -/
theorem digits_base_10_bytes_eq :
    std_1_itoa_digits_base_10Atom.bytes = digitsBase10Table := by
  decide

/-- Length of `std_1_itoa_digits_base_10Atom.bytes` equals its declared `size` (`200`). -/
theorem digits_base_10_bytes_len :
    std_1_itoa_digits_base_10Atom.bytes.length = std_1_itoa_digits_base_10Atom.size := by
  rw [digits_base_10_bytes_eq]
  exact digitsBase10Table_length

/-- 2-byte slice at offset `2 * i` (`i < 100`) in `std_1_itoa_digits_base_10Atom.bytes`. -/
theorem digits_base_10_slice (i : Nat) (hi : i < 100) :
    (std_1_itoa_digits_base_10Atom.bytes.drop (2 * i)).take 2 = twoDigitBytes i := by
  rw [digits_base_10_bytes_eq]
  exact digitsBase10Table_slice i hi

end -- public section

/-! ## 2. `bvInsertBits` Constants & 2-Origin `Shallow` Memory State -/

private theorem bvIns_1000000 : bvInsertBits 16 16 (0x4240#32 : BitVec 32) 0x0f#32 = 1000000#32 := by decide
private theorem bvIns_100000000 : bvInsertBits 16 16 (0xe100#32 : BitVec 32) 0x05f5#32 = 100000000#32 := by decide
private theorem bvIns_div100m : bvInsertBits 16 16 (0x3b89#32 : BitVec 32) 0x55e6#32 = 0x55e63b89#32 := by decide
private theorem bvIns_div1m_v1 : bvInsertBits 16 16 (0xde83#32 : BitVec 32) 0x431b#32 = 0x431bde83#32 := by decide
private theorem bvIns_div1m_v2 : bvInsertBits 16 16 (0x7bd1#32 : BitVec 32) 0x0863#32 = 0x08637bd1#32 := by decide
private theorem bvIns_div10k_v1 : bvInsertBits 16 16 (0x1759#32 : BitVec 32) 0xd1b7#32 = 0xd1b71759#32 := by decide
private theorem bvIns_div10k_v2 : bvInsertBits 16 16 (0x8db9#32 : BitVec 32) 0x0006#32 = 0x00068db9#32 := by decide
private theorem bvIns_9999999 : bvInsertBits 16 16 (0x967f#32 : BitVec 32) 0x0098#32 = 9999999#32 := by decide
private theorem bvIns_999999999 : bvInsertBits 16 16 (0xc9ff#32 : BitVec 32) 0x3b9a#32 = 999999999#32 := by decide

private theorem arm64V4Arch_symAddr_eq (e : Arm64EnvCtx) (s : SymId) :
    arm64V4Arch.symAddr e s = e.symAddr s := rfl

private theorem bv32_trunc64_zext32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_omega
private theorem bv8_trunc64_zext32 (x : BitVec 32) : (x.zeroExtend 64).truncate 8 = x.truncate 8 := by bv_omega

/-- 2-origin `MemState`: origin `0` = mutable 10-byte output buffer `dst`;
    origin `1` = read-only 200-byte `__digits_base_10` table. -/
private def base10State (dst tblAddr : BitVec 64) (buf : Bytes) : MemState where
  origins := [some ⟨.mut, ⟨dst, 10⟩⟩, some ⟨.immut .discarded, ⟨tblAddr, 200⟩⟩]
  bytes := fun i => match i with | 0 => buf | 1 => std_1_itoa_digits_base_10Atom.bytes | _ => []

private theorem base10State_wellSized (dst tblAddr : BitVec 64) {buf : Bytes} (hbuf : buf.length = 10) :
    (base10State dst tblAddr buf).WellSized := by
  intro i o ho
  match i with
  | 0 => simp [base10State] at ho; subst ho; exact hbuf
  | 1 => simp [base10State] at ho; subst ho; exact digits_base_10_bytes_len
  | _ + 2 => simp [base10State] at ho

private theorem base10State_interp (dst tblAddr : BitVec 64) (buf : Bytes) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep) (base10State dst tblAddr buf) =
      (ptsTo dst .full buf ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) := by
  simp [base10State, sepConj_emp]

private theorem base10State_storeVal_u8 (dst tblAddr : BitVec 64) (w t : Bytes) (b : BitVec 8)
    (_ht : 1 ≤ t.length) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        ((base10State dst tblAddr (w ++ t)).storeVal .w8 ⟨0, w.length, 1⟩ (.int .w8 b)) =
      Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        (base10State dst tblAddr ((w ++ [b]) ++ t.drop 1)) := by
  have heq : (w ++ t).take w.length ++ [b] ++ (w ++ t).drop (w.length + 1) = (w ++ [b]) ++ t.drop 1 := by
    rw [List.take_left, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show w.length + 1 - w.length = 1 by omega]
  simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
    base10State, Val.encodeLE, Val.asInt, ↓reduceDIte, shallow_interp_cons_some,
    shallow_interpFrom_cons_some, shallow_interpFrom_nil, sepConj_emp,
    ↓reduceIte, Nat.one_ne_zero, beq_iff_eq]
  rw [heq]

private theorem base10State_storeVal_u16 (dst tblAddr : BitVec 64) (w t : Bytes) (d : Nat)
    (hd : d < 100) (_ht : 2 ≤ t.length) :
    Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        ((base10State dst tblAddr (w ++ t)).storeVal .w16 ⟨0, w.length, 2⟩ (.int .w16 (twoDigitU16 d))) =
      Shallow.interp (L := AtomSep.IPM.instIpmLogicAtomSep)
        (base10State dst tblAddr ((w ++ twoDigitBytes d) ++ t.drop 2)) := by
  have heq : (w ++ t).take w.length ++ twoDigitBytes d ++ (w ++ t).drop (w.length + 2) =
      (w ++ twoDigitBytes d) ++ t.drop 2 := by
    rw [List.take_left, List.drop_append, List.drop_of_length_le (by omega), List.nil_append,
        show w.length + 2 - w.length = 2 by omega]
  simp only [MemState.storeVal, MemState.writeSlice, MemState.writeOrigin, spliceBytes,
    base10State, Val.encodeLE, Val.asInt, ↓reduceDIte, leBytes16_twoDigitU16 d hd,
    shallow_interp_cons_some, shallow_interpFrom_cons_some, shallow_interpFrom_nil, sepConj_emp,
    ↓reduceIte, Nat.one_ne_zero, beq_iff_eq]
  rw [heq]

private theorem wpOps_load_digits_shallow
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst tblAddr : BitVec 64} {buf : Bytes} {addrVar : VarId} {d : Nat}
    (hbuf : buf.length = 10) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64) (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = tblAddr + BitVec.ofNat 64 (2 * d))
    (hCont : (Shallow.interp (base10State dst tblAddr buf) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 (twoDigitU16 d) :: env) k) :
    (Shallow.interp (base10State dst tblAddr buf) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.load .w16 addrVar :: rest) env k := by
  have hRes : Resolves (base10State dst tblAddr buf).origins (tblAddr + BitVec.ofNat 64 (2 * d)) 2
      ⟨1, 2 * d, 2⟩ :=
    ⟨rfl, ⟨.immut .discarded, ⟨tblAddr, 200⟩⟩, rfl, htbl, by dsimp; omega, rfl⟩
  refine wpOps_cons_load_shallow_erased (w := .w16) (s := ⟨1, 2 * d, 2⟩)
    hAddr hRes (base10State_wellSized dst tblAddr hbuf) ?_
  have hLd : (base10State dst tblAddr buf).loadVal .w16 ⟨1, 2 * d, 2⟩ = .int .w16 (twoDigitU16 d) := by
    simp only [MemState.loadVal, MemState.readSlice, base10State, digits_base_10_slice d hd]
    rw [← leBytes16_twoDigitU16 d hd, val_decodeLE_w16]
  rw [hLd]; exact hCont

private theorem wpOps_store_u8_shallow
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst tblAddr : BitVec 64} {w t : Bytes} {addrVar valVar : VarId} {b : BitVec 8}
    (hlen : w.length + t.length = 10) (ht : 1 ≤ t.length) (hdst : dst.toNat + 10 ≤ 2 ^ 64)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 w.length)
    (hVal : envGet env valVar = .int .w8 b)
    (hCont : (Shallow.interp (base10State dst tblAddr ((w ++ [b]) ++ t.drop 1)) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interp (base10State dst tblAddr (w ++ t)) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k := by
  have hWr : Writable (base10State dst tblAddr (w ++ t)).origins ⟨0, w.length, 1⟩ :=
    ⟨⟨.mut, ⟨dst, 10⟩⟩, rfl, rfl, hdst, by dsimp; omega⟩
  have hRes : Resolves (base10State dst tblAddr (w ++ t)).origins (dst + BitVec.ofNat 64 w.length) 1
      ⟨0, w.length, 1⟩ :=
    ⟨rfl, ⟨.mut, ⟨dst, 10⟩⟩, rfl, hdst, by dsimp; omega, rfl⟩
  refine wpOps_cons_store_shallow_erased (w := .w8) (s := ⟨0, w.length, 1⟩)
    hAddr hWr hRes (base10State_wellSized dst tblAddr (by simp; omega)) ?_
  rw [hVal, base10State_storeVal_u8 dst tblAddr w t b ht]
  exact hCont

private theorem wpOps_store_u16_shallow
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {dst tblAddr : BitVec 64} {w t : Bytes} {addrVar valVar : VarId} {d : Nat}
    (hlen : w.length + t.length = 10) (ht : 2 ≤ t.length) (hdst : dst.toNat + 10 ≤ 2 ^ 64)
    (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 w.length)
    (hVal : envGet env valVar = .int .w16 (twoDigitU16 d))
    (hCont : (Shallow.interp (base10State dst tblAddr ((w ++ twoDigitBytes d) ++ t.drop 2)) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest env k) :
    (Shallow.interp (base10State dst tblAddr (w ++ t)) ∗ emp) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (.store .w16 addrVar valVar :: rest) env k := by
  have hWr : Writable (base10State dst tblAddr (w ++ t)).origins ⟨0, w.length, 2⟩ :=
    ⟨⟨.mut, ⟨dst, 10⟩⟩, rfl, rfl, hdst, by dsimp; omega⟩
  have hRes : Resolves (base10State dst tblAddr (w ++ t)).origins (dst + BitVec.ofNat 64 w.length) 2
      ⟨0, w.length, 2⟩ :=
    ⟨rfl, ⟨.mut, ⟨dst, 10⟩⟩, rfl, hdst, by dsimp; omega, rfl⟩
  refine wpOps_cons_store_shallow_erased (w := .w16) (s := ⟨0, w.length, 2⟩)
    hAddr hWr hRes (base10State_wellSized dst tblAddr (by simp; omega)) ?_
  rw [hVal, base10State_storeVal_u16 dst tblAddr w t d hd ht]
  exact hCont

private abbrev base10PostAb (ab : AllocaId → BitVec 64) (dst : BitVec 64) (val : BitVec 32) :
    List Val → SepProp :=
  fun rets =>
    |==> (allocaRes base10U32_l1.allocas ab ∗
      ⌜rets = [.int .w64 (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)]⌝ ∗
      ptsTo dst .full (decimalBytesNat val.toNat) ∗
      ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
        (10 - (decimalBytesNat val.toNat).length))

private theorem base10_finish_shallow {dst tblAddr : BitVec 64} {val : BitVec 32}
    {ab : AllocaId → BitVec 64} {buf : Bytes} (t : Bytes) {retVal : BitVec 64}
    (hbuf : buf = decimalBytesNat val.toNat ++ t)
    (ht : t.length = 10 - (decimalBytesNat val.toNat).length)
    (hret : retVal = dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length) :
    (Shallow.interp (base10State dst tblAddr buf) ∗ emp) ⊢
      base10PostAb ab dst val [.int .w64 retVal] := by
  subst hbuf; subst hret
  have hle : (decimalBytesNat val.toNat).length ≤ 10 := decimalBytesNat_u32_length_le val.toNat val.isLt
  rw [sepConj_emp, base10State_interp]
  refine Entails.trans (sepConj_elim_left _ _) ?_
  rw [ptsTo_append (by omega)]
  have hUninit : ptsTo (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length) .full t ⊢
      |==> ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
        (10 - (decimalBytesNat val.toNat).length) := by
    rw [← ht]; exact ptsTo_uninit_of_full _ _
  refine Entails.trans (sepConj_mono_right _ hUninit) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  change _ ⊢ (emp ∗ ⌜_⌝ ∗ _ ∗ _)
  rw [emp_sepConj]
  exact pure_sepConj_intro_left rfl (Entails.refl _)

/-! ## 3. Digit-Count Leaf Blocks (`1..10` Digits) -/

private theorem base10U32_blk4
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hval : x1.truncate 32 = val) (hlt : val.toNat < 10)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        4 [.int .w64 dst, .int .w64 x1] := by
  have hdec := decimalBytesNat_lt_10 hlt
  have hvo : val = BitVec.ofNat 32 val.toNat := by simp
  wp_erased_enter; wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u8_shallow (b := BitVec.ofNat 8 (0x30 + val.toNat))
    (by simp [hbs0]) (by omega) hdst (by simp [envGet])
    (by simp only [envGet, List.getD_cons_zero, hval, bv8_trunc64_zext32]
        congr 1
        conv => lhs; rw [hvo]
        exact bv32_orr_0x30_trunc8 hlt) ?_
  wp_erased_steps
  exact base10_finish_shallow (bs0.drop 1) (by rw [hdec]; simp) (by rw [hdec]; simp [hbs0]) (by rw [hdec]; simp)

private theorem base10U32_blk17
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hval : x1.truncate 32 = val) (hge : 10 ≤ val.toNat) (hlt : val.toNat < 100)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        17 [.int .w64 dst, .int .w64 x1] := by
  have hdec := decimalBytesNat_2 hge hlt
  have hvo : val = BitVec.ofNat 32 val.toNat := by simp
  wp_erased_enter; wp_erased_pure
  refine wpOps_load_digits_shallow hbs0 htbl hlt
    (by simp only [envGet, List.getD_cons_zero, Val.as64, arm64V4Arch_symAddr_eq, hsym0, hval]
        rw [show BitVec.zeroExtend 64 val = BitVec.ofNat 64 val.toNat by
              conv => lhs; rw [hvo]
              exact bv64_zext32_ofNat (by omega),
            bv64_shl1_ofNat hlt]) ?_
  wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u16_shallow (d := val.toNat)
    (by simp [hbs0]) (by omega) hdst hlt (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow (bs0.drop 2) (by rw [hdec]) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk13
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hge : 100 ≤ val.toNat) (hlt : val.toNat < 1000)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        13 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat / 100)),
            .int .w64 (BitVec.ofNat 64 (val.toNat % 100))] := by
  have hdec := decimalBytesNat_3 hge hlt
  have hq : val.toNat / 100 < 10 := by omega
  have hr : val.toNat % 100 < 100 := by omega
  wp_erased_enter; wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u8_shallow (b := BitVec.ofNat 8 (0x30 + val.toNat / 100))
    (by simp [hbs0]) (by omega) hdst (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_orr_0x30_trunc8 hq) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0]) htbl hr
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := val.toNat % 100)
    (by simp [hbs0]) (by simp [hbs0]) hdst hr (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow ((bs0.drop 1).drop 2) (by rw [hdec]; simp) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk18
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hge : 1000 ≤ val.toNat) (hlt : val.toNat < 10000)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        18 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat / 100)),
            .int .w64 (BitVec.ofNat 64 (val.toNat % 100))] := by
  have hdec := decimalBytesNat_4 hge hlt
  have hq : val.toNat / 100 < 100 := by omega
  have hr : val.toNat % 100 < 100 := by omega
  wp_erased_enter; wp_erased_pure
  refine wpOps_load_digits_shallow hbs0 htbl hq
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u16_shallow (d := val.toNat / 100)
    (by simp [hbs0]) (by omega) hdst hq (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hr
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := val.toNat % 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hr (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow ((bs0.drop 2).drop 2) (by rw [hdec]) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk9
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hval : x1.truncate 32 = val) (hge : 10000 ≤ val.toNat) (hlt : val.toNat < 100000)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        9 [.int .w64 dst, .int .w64 x1, .int .w64 (BitVec.ofNat 64 (val.toNat / 10000))] := by
  have hdec := decimalBytesNat_5 hge hlt
  let r := val.toNat % 10000
  have hr_lt : r < 10000 := by omega
  have hd0 : val.toNat / 10000 < 10 := by omega
  have hd1 : r / 100 < 100 := by omega
  have hd2 : r % 100 < 100 := by omega
  have hrem : val - BitVec.ofNat 32 (val.toNat / 10000) * 10000#32 = BitVec.ofNat 32 r := by
    have hvo : val = BitVec.ofNat 32 val.toNat := by simp
    conv => lhs; arg 1; rw [hvo]
    exact bv32_msub (by omega) val.isLt (by decide)
  wp_erased_enter; wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u8_shallow (b := BitVec.ofNat 8 (0x30 + val.toNat / 10000))
    (by simp [hbs0]) (by omega) hdst (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_orr_0x30_trunc8 hd0) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0]) htbl hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, hval, bv32_trunc64_ofNat, bv32_trunc64_zext32,
          hrem, bv_div100_u14 hr_lt, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r / 100)
    (by simp [hbs0]) (by simp [hbs0]) hdst hd1 (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, hval, bv32_trunc64_ofNat, bv32_trunc64_zext32,
          hrem, bv_div100_u14 hr_lt, bv32_msub_100,
          bv64_zext32_ofNat, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r % 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd2 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow (((bs0.drop 1).drop 2).drop 2) (by rw [hdec]; simp [r]) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk15
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hval : x1.truncate 32 = val) (hge : 100000 ≤ val.toNat) (hlt : val.toNat < 1000000)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        15 [.int .w64 dst, .int .w64 x1, .int .w64 (BitVec.ofNat 64 (val.toNat / 10000))] := by
  have hdec := decimalBytesNat_6 hge hlt
  let r := val.toNat % 10000
  have hr_lt : r < 10000 := by omega
  have hd0 : val.toNat / 10000 < 100 := by omega
  have hd1 : r / 100 < 100 := by omega
  have hd2 : r % 100 < 100 := by omega
  have hrem : val - BitVec.ofNat 32 (val.toNat / 10000) * 10000#32 = BitVec.ofNat 32 r := by
    have hvo : val = BitVec.ofNat 32 val.toNat := by simp
    conv => lhs; arg 1; rw [hvo]
    exact bv32_msub (by omega) val.isLt (by decide)
  wp_erased_enter; wp_erased_pure
  refine wpOps_load_digits_shallow hbs0 htbl hd0
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u16_shallow (d := val.toNat / 10000)
    (by simp [hbs0]) (by omega) hdst hd0 (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, hval, bv32_trunc64_ofNat, bv32_trunc64_zext32,
          hrem, bv_div100_ubfx hr_lt, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r / 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd1 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, hval, bv32_trunc64_ofNat, bv32_trunc64_zext32,
          hrem, bv_div100_ubfx hr_lt, bv32_msub_100,
          bv64_zext32_ofNat, bv64_and_ffff_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r % 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd2 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow (((bs0.drop 2).drop 2).drop 2) (by rw [hdec]) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk7
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hge : 1000000 ≤ val.toNat) (hlt : val.toNat < 10000000)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        7 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat % 1000000)),
           .int .w64 (BitVec.ofNat 64 (val.toNat / 1000000))] := by
  have hdec := decimalBytesNat_7 hge hlt
  let r1 := val.toNat % 1000000
  let r2 := r1 % 10000
  have hr1_lt : r1 < 1000000 := by omega
  have hr2_lt : r2 < 10000 := by omega
  have hd0 : val.toNat / 1000000 < 10 := by omega
  have hd1 : r1 / 10000 < 100 := by omega
  have hd2 : r2 / 100 < 100 := by omega
  have hd3 : r2 % 100 < 100 := by omega
  wp_erased_enter; wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u8_shallow (b := BitVec.ofNat 8 (0x30 + val.toNat / 1000000))
    (by simp [hbs0]) (by omega) hdst (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_add_0x30_trunc8 hd0) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0]) htbl hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div10k_v2, 
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div10k_v2_64, bv64_shl1_ofNat, r1]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r1 / 10000)
    (by simp [hbs0]) (by simp [hbs0]) hdst hd1 (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div10k_v2, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div10k_v2_64, bv32_msub_10000,
          bv_div100_ubfx, bv64_shl1_ofNat, r1, r2]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r2 / 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd2 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div10k_v2, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div10k_v2_64, bv32_msub_10000,
          bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r2 % 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd3 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow ((((bs0.drop 1).drop 2).drop 2).drop 2)
    (by rw [hdec]; simp [r1, r2]) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk14
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hge : 10000000 ≤ val.toNat) (hlt : val.toNat < 100000000)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        14 [.int .w64 dst, .int .w64 (BitVec.ofNat 64 (val.toNat % 1000000)),
            .int .w64 (BitVec.ofNat 64 (val.toNat / 1000000))] := by
  have hdec := decimalBytesNat_8 hge hlt
  let r1 := val.toNat % 1000000
  let r2 := r1 % 10000
  have hr1_lt : r1 < 1000000 := by omega
  have hr2_lt : r2 < 10000 := by omega
  have hd0 : val.toNat / 1000000 < 100 := by omega
  have hd1 : r1 / 10000 < 100 := by omega
  have hd2 : r2 / 100 < 100 := by omega
  have hd3 : r2 % 100 < 100 := by omega
  wp_erased_enter; wp_erased_pure
  refine wpOps_load_digits_shallow hbs0 htbl hd0
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u16_shallow (d := val.toNat / 1000000)
    (by simp [hbs0]) (by omega) hdst hd0 (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div10k_v1_64, bv64_shl1_ofNat, r1]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r1 / 10000)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd1 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv64_shl1_ofNat, r1, r2]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r2 / 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd2 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r2 % 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd3 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow ((((bs0.drop 2).drop 2).drop 2).drop 2)
    (by rw [hdec]) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk11
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hge : 100000000 ≤ val.toNat) (hlt : val.toNat < 1000000000)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        11 [.int .w64 dst, .int .w64 1000000#64,
            .int .w64 (BitVec.ofNat 64 (val.toNat % 100000000)),
            .int .w64 (BitVec.ofNat 64 (val.toNat / 100000000))] := by
  have hdec := decimalBytesNat_9 hge hlt
  let r1 := val.toNat % 100000000
  let r2 := r1 % 1000000
  let r3 := r2 % 10000
  have hr1_lt : r1 < 100000000 := by omega
  have hr2_lt : r2 < 1000000 := by omega
  have hr3_lt : r3 < 10000 := by omega
  have hd0 : val.toNat / 100000000 < 10 := by omega
  have hd1 : r1 / 1000000 < 100 := by omega
  have hd2 : r2 / 10000 < 100 := by omega
  have hd3 : r3 / 100 < 100 := by omega
  have hd4 : r3 % 100 < 100 := by omega
  wp_erased_enter; wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u8_shallow (b := BitVec.ofNat 8 (0x30 + val.toNat / 100000000))
    (by simp [hbs0]) (by omega) hdst (by simp [envGet])
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, bv32_trunc64_ofNat, bv8_trunc64_zext32]
        congr 1; exact bv32_orr_0x30_trunc8 hd0) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0]) htbl hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v2, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v2_64, bv64_shl1_ofNat, r1]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r1 / 1000000)
    (by simp [hbs0]) (by simp [hbs0]) hdst hd1 (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v2, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v2_64,
          show (1000000#64 : BitVec 64).truncate 32 = 1000000#32 from rfl,
          bv32_msub_1000000, bv_div10k_v1_64, bv64_shl1_ofNat, r1, r2]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r2 / 10000)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd2 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v2, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v2_64,
          show (1000000#64 : BitVec 64).truncate 32 = 1000000#32 from rfl,
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv64_shl1_ofNat, r1, r2, r3]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r3 / 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd3 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd4
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v2, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v2_64,
          show (1000000#64 : BitVec 64).truncate 32 = 1000000#32 from rfl,
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2, r3]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r3 % 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd4 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow (((((bs0.drop 1).drop 2).drop 2).drop 2).drop 2)
    (by rw [hdec]; simp [r1, r2, r3]) (by rw [hdec]; simp [hbs0, twoDigitBytes]) (by rw [hdec]; simp [twoDigitBytes])

private theorem base10U32_blk16
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hge : 1000000000 ≤ val.toNat)
    (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (Shallow.interp (base10State dst tblAddr bs0) ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (base10PostAb ab dst val) (base10PostAb ab dst val) (fun out _ => onExit out)
        16 [.int .w64 dst, .int .w64 1000000#64,
            .int .w64 (BitVec.ofNat 64 (val.toNat % 100000000)),
            .int .w64 (BitVec.ofNat 64 (val.toNat / 100000000))] := by
  have hval_lt : val.toNat < 2 ^ 32 := val.isLt
  have hdec := decimalBytesNat_10 hge (by omega)
  let r1 := val.toNat % 100000000
  let r2 := r1 % 1000000
  let r3 := r2 % 10000
  have hr1_lt : r1 < 100000000 := by omega
  have hr2_lt : r2 < 1000000 := by omega
  have hr3_lt : r3 < 10000 := by omega
  have hd0 : val.toNat / 100000000 < 100 := by omega
  have hd1 : r1 / 1000000 < 100 := by omega
  have hd2 : r2 / 10000 < 100 := by omega
  have hd3 : r3 / 100 < 100 := by omega
  have hd4 : r3 % 100 < 100 := by omega
  wp_erased_enter; wp_erased_pure
  refine wpOps_load_digits_shallow hbs0 htbl hd0
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat]) ?_
  wp_erased_pure
  change (Shallow.interp (base10State dst tblAddr ([] ++ bs0)) ∗ emp) ⊢ _
  refine wpOps_store_u16_shallow (d := val.toNat / 100000000)
    (by simp [hbs0]) (by omega) hdst hd0 (by simp [envGet]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v1_64, bv64_shl1_ofNat, r1]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r1 / 1000000)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd1 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v1, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v1_64,
          show (1000000#64 : BitVec 64).truncate 32 = 1000000#32 from rfl,
          bv32_msub_1000000, bv_div10k_v1_64, bv64_shl1_ofNat, r1, r2]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r2 / 10000)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd2 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v1, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v1_64,
          show (1000000#64 : BitVec 64).truncate 32 = 1000000#32 from rfl,
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv64_shl1_ofNat, r1, r2, r3]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r3 / 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd3 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_pure
  refine wpOps_load_digits_shallow (by simp [hbs0, twoDigitBytes]) htbl hd4
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64,
          arm64V4Arch_symAddr_eq, hsym0, bvIns_div1m_v1, bvIns_div10k_v1, bv32_trunc64_zext32,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv_div1m_v1_64,
          show (1000000#64 : BitVec 64).truncate 32 = 1000000#32 from rfl,
          bv32_msub_1000000, bv_div10k_v1_64, bv32_msub_10000,
          bv_div100_ubfx, bv32_msub_100,
          bv64_and_ffff_ofNat, bv64_shl1_ofNat, r1, r2, r3]) ?_
  wp_erased_pure
  refine wpOps_store_u16_shallow (d := r3 % 100)
    (by simp [hbs0, twoDigitBytes]) (by simp [hbs0]) hdst hd4 (by simp [envGet, twoDigitBytes]) (by simp [envGet]) ?_
  wp_erased_steps
  exact base10_finish_shallow (((((bs0.drop 2).drop 2).drop 2).drop 2).drop 2)
    (by rw [hdec]; unfold tenDigitBytes; simp [r1, r2, r3])
    (by rw [hdec]; simp [hbs0, tenDigitBytes, twoDigitBytes])
    (by rw [hdec]; simp [tenDigitBytes, twoDigitBytes])

/-! ## 4. Public `wpFnTerm` Body Theorem -/

public section

/-- Complete ProofLib V4 `Shallow` body WP theorem for `base10U32_l1`
    (`std::__1::__itoa::__base_10_u32`), covering all 10 loop-free digit-count branches. -/
theorem base10U32_wpFnTerm
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {dst tblAddr x1 : BitVec 64} {val : BitVec 32} {bs0 : Bytes}
    (hsym0 : envCtx.symAddr 0 = tblAddr) (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hval : x1.truncate 32 = val) (hdst : dst.toNat + 10 ≤ 2 ^ 64) (hbs0 : bs0.length = 10) :
    (ptsTo dst .full bs0 ∗ ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } base10U32_l1 ab
        (fun rets => |==> (allocaRes base10U32_l1.allocas ab ∗
          ⌜rets = [.int .w64 (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)]⌝ ∗
          ptsTo dst .full (decimalBytesNat val.toNat) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length)))
        (fun rets => |==> (allocaRes base10U32_l1.allocas ab ∗
          ⌜rets = [.int .w64 (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)]⌝ ∗
          ptsTo dst .full (decimalBytesNat val.toNat) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length)))
        (fun out _ => onExit out) [.int .w64 dst, .int .w64 x1] := by
  refine Entails.trans (Q := Shallow.interp (base10State dst tblAddr bs0) ∗ emp)
    (by rw [sepConj_emp, base10State_interp]; exact Entails.refl _) ?_
  have hval_lt : val.toNat < 2 ^ 32 := val.isLt
  have hval_ofNat : val = BitVec.ofNat 32 val.toNat := by simp
  wp_erased_steps
  simp only [bv32_trunc64_zext32, bvIns_1000000, hval]
  wp_erased_split h1m
  · have h1m_le : 1000000 ≤ val.toNat := by
      have h : (1000000#32).ule val = true := by simpa [Val.asBool] using h1m
      simp only [BitVec.ule, decide_eq_true_eq] at h; bv_omega
    wp_erased_steps
    simp only [bv32_trunc64_zext32, bvIns_100000000, hval]
    wp_erased_split h100m
    · have h100m_le : 100000000 ≤ val.toNat := by
        have h : (100000000#32).ule val = true := by simpa [Val.asBool] using h100m
        simp only [BitVec.ule, decide_eq_true_eq] at h; bv_omega
      wp_erased_steps
      simp only [bv32_trunc64_zext32, bvIns_999999999, hval]
      have hrem : val - BitVec.ofNat 32 (val.toNat / 100000000) * 100000000#32 =
          BitVec.ofNat 32 (val.toNat % 100000000) := by
        conv => lhs; arg 1; rw [hval_ofNat]
        exact bv32_msub (d := 100000000) (by omega) hval_lt (by decide)
      wp_erased_split h1g
      · have h1g_le : 1000000000 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h1g; bv_omega
        simp (discharger := omega) only [bvIns_div100m, bv_div100m_u32 val,
          bv32_trunc64_ofNat, hrem, bv64_zext32_ofNat,
          show BitVec.setWidth 64 1000000#32 = 1000000#64 by decide]
        exact base10U32_blk16 hsym0 htbl h1g_le hdst hbs0
      · have h1g_lt : val.toNat < 1000000000 := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ule,
            decide_eq_false_iff_not] at h1g; bv_omega
        simp (discharger := omega) only [bvIns_div100m, bv_div100m_u32 val,
          bv32_trunc64_ofNat, hrem, bv64_zext32_ofNat,
          show BitVec.setWidth 64 1000000#32 = 1000000#64 by decide]
        exact base10U32_blk11 hsym0 htbl h100m_le h1g_lt hdst hbs0
    · have h100m_lt : val.toNat < 100000000 := by
        have h : (100000000#32).ule val = false := by simpa [Val.asBool] using h100m
        simp only [BitVec.ule, decide_eq_false_iff_not] at h; bv_omega
      wp_erased_steps
      simp only [bv32_trunc64_zext32, bvIns_9999999, hval]
      have hdiv1m : (val.zeroExtend 64 * 0x431bde83#64) >>> 50 =
          BitVec.ofNat 64 (val.toNat / 1000000) := by
        have h := bv_div1m_v1 (n := val.toNat) h100m_lt
        rwa [← hval_ofNat] at h
      have hrem1m : val - BitVec.ofNat 32 (val.toNat / 1000000) * 1000000#32 =
          BitVec.ofNat 32 (val.toNat % 1000000) := by
        conv => lhs; arg 1; rw [hval_ofNat]
        exact bv32_msub (d := 1000000) (by omega) hval_lt (by decide)
      wp_erased_split h10m
      · have h10m_le : 10000000 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h10m; bv_omega
        simp (discharger := omega) only [bvIns_div1m_v1, hdiv1m,
          bv32_trunc64_ofNat, hrem1m, bv64_zext32_ofNat]
        exact base10U32_blk14 hsym0 htbl h10m_le h100m_lt hdst hbs0
      · have h10m_lt : val.toNat < 10000000 := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ule,
            decide_eq_false_iff_not] at h10m; bv_omega
        simp (discharger := omega) only [bvIns_div1m_v1, hdiv1m,
          bv32_trunc64_ofNat, hrem1m, bv64_zext32_ofNat]
        exact base10U32_blk7 hsym0 htbl h1m_le h10m_lt hdst hbs0
  · have h1m_lt : val.toNat < 1000000 := by
      have h : (1000000#32).ule val = false := by simpa [Val.asBool] using h1m
      simp only [BitVec.ule, decide_eq_false_iff_not] at h; bv_omega
    wp_erased_steps
    simp only [bv32_trunc64_zext32, hval]
    wp_erased_split h10k
    · have h10k_le : 10000 ≤ val.toNat := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
          decide_eq_true_eq] at h10k; bv_omega
      wp_erased_steps
      simp only [bv32_trunc64_zext32, hval]
      have hdiv10k : (val.zeroExtend 64 * 0xd1b71759#64) >>> 45 =
          BitVec.ofNat 64 (val.toNat / 10000) := by
        have h := bv_div10k_v1 (n := val.toNat) h1m_lt
        rwa [← hval_ofNat] at h
      have hz10k : BitVec.zeroExtend 64 0xd1b71759#32 = 0xd1b71759#64 := by decide
      wp_erased_split h100k
      · have h100k_le : 100000 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h100k
          have hne : (val >>> 5).toNat ≠ 3124 := fun h => h100k.2 (by bv_omega)
          have hle : 3124 ≤ (val >>> 5).toNat := by simpa using h100k.1
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at hne hle; omega
        simp only [bvIns_div10k_v1, hz10k, hdiv10k]
        exact base10U32_blk15 hsym0 htbl hval h100k_le h1m_lt hdst hbs0
      · have h100k_lt : val.toNat < 100000 := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ule,
            decide_eq_false_iff_not] at h100k
          rcases h100k with h | h
          · rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at h; simp at h; omega
          · have heq : (val >>> 5).toNat = 3124 := by bv_omega
            rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow] at heq; omega
        simp only [bvIns_div10k_v1, hz10k, hdiv10k]
        exact base10U32_blk9 hsym0 htbl hval h10k_le h100k_lt hdst hbs0
    · have h10k_lt : val.toNat < 10000 := by
        simp only [Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ule,
          decide_eq_false_iff_not] at h10k; bv_omega
      wp_erased_steps
      simp only [hval]
      wp_erased_split h100
      · have h100_le : 100 ≤ val.toNat := by
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
            decide_eq_true_eq] at h100; bv_omega
        wp_erased_steps
        simp only [bv32_trunc64_zext32, hval]
        have hdiv100 : (((val >>> 2) &&& 0x3fff#32) * 0x147b#32) >>> 17 =
            BitVec.ofNat 32 (val.toNat / 100) := by
          have h := bv_div100_ubfx (n := val.toNat) h10k_lt
          rwa [← hval_ofNat] at h
        have hrem100 : val - BitVec.ofNat 32 (val.toNat / 100) * 100#32 =
            BitVec.ofNat 32 (val.toNat % 100) := by
          conv => lhs; arg 1; rw [hval_ofNat]
          exact bv32_msub (d := 100) (by omega) hval_lt (by decide)
        wp_erased_split h1k
        · have h1k_le : 1000 ≤ val.toNat := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
              decide_eq_true_eq] at h1k; bv_omega
          simp (discharger := omega) only [hdiv100, hrem100, bv64_zext32_ofNat]
          exact base10U32_blk18 hsym0 htbl h1k_le h10k_lt hdst hbs0
        · have h1k_lt : val.toNat < 1000 := by
            simp only [Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ule,
              decide_eq_false_iff_not] at h1k; bv_omega
          simp (discharger := omega) only [hdiv100, hrem100, bv64_zext32_ofNat]
          exact base10U32_blk13 hsym0 htbl h100_le h1k_lt hdst hbs0
      · have h100_lt : val.toNat < 100 := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ule,
            decide_eq_false_iff_not] at h100; bv_omega
        wp_erased_steps
        simp only [hval]
        wp_erased_split h10
        · have h10_le : 10 ≤ val.toNat := by
            simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, BitVec.ule,
              decide_eq_true_eq] at h10; bv_omega
          exact base10U32_blk17 hsym0 htbl hval h10_le h100_lt hdst hbs0
        · have h10_lt : val.toNat < 10 := by
            simp only [Bool.and_eq_false_iff, Bool.not_eq_false', beq_iff_eq, BitVec.ule,
              decide_eq_false_iff_not] at h10; bv_omega
          exact base10U32_blk4 hval h10_lt hdst hbs0

end -- public section

end VerifiedLibraries.Libcxx
