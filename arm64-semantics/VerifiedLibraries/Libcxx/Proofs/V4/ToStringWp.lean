/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper
public import VerifiedLibraries.Libcxx.Generated.LibcxxAtoms
public import VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
public import VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp
public import VerifiedLibraries.Libcxx.Proofs.Containers.StringAt
public import VerifiedLibraries.Libcxx.Proofs.Pure.DecimalFormat

import ProofLib.BV.Solve
import ProofLib.Core.V4.Tactics
import ProofLib.Pure.Bytes
import ProofLib.Sep.Tactics
import VerifiedLibraries.Libcxx.Proofs.ShallowHelpers
import VerifiedLibraries.Libcxx.Proofs.V4.ToStringBase10Wp

/-!
# ProofLib V4 `Shallow` Body WP Proofs for `std::to_string(int)` and `std::to_string(unsigned long)`

Proves the complete `wpFnTerm` body theorems `toStringInt_wpFnTerm` (`toStringInt_l1`,
`std_1_to_stringAtom`, 65 insns, `sret` in `x8`, 16-byte local stack buffer) and
`toStringSize_wpFnTerm` (`toStringSize_l1`, `string_std_1_to_string_s137Atom`, 105 insns,
`sret` in `x8`, 32-byte local stack buffer, 10-digit `Shallow` RO table formatter over
`std_1_itoa_digits_base_10Atom`). Both functions always produce an SSO `LibcxxStringSsoAt`
(`1..11` or `1..20` bytes ≤ `22` SSO max) with zero heap allocation.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Libcxx

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics
open ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Libcxx.Pure
open VerifiedLibraries.Libcxx.Generated.ToStringIntDecomp
open VerifiedLibraries.Libcxx.Generated.ToStringSizeDecomp

/-! ## 1. Public V4 Callee Specifications (`__base_10_u32` and `memcpy`) -/

public section

/-- V4 call spec for `std::__1::__itoa::__base_10_u32(char* dst, uint32_t val)` (`ccId = 1`). -/
@[expose] def toStringBase10V4Spec (val : BitVec 32) : V4CallSpec SepProp :=
  mkV4GprSpec 1 2 1
    (fun xs => match xs with
      | [dst, x1] => ⌜x1.truncate 32 = val ∧ dst.toNat + 10 ≤ 2 ^ 64⌝ ∗ ptsToUninit dst 10
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, _], [ret] =>
          ⌜ret = dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗
          ptsTo dst .full (decimalBytesNat val.toNat) ∗
          ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length)
      | _, _ => ⌜False⌝)

/-- V4 call spec for `memcpy(dst, src, n)` into an uninitialized destination (`ccId = 2`). -/
@[expose] def toStringMemcpyV4Spec (bs : List (BitVec 8)) : V4CallSpec SepProp :=
  mkV4GprSpec 2 3 1
    (fun xs => match xs with
      | [dst, src, n] =>
          ⌜bs.length = n.toNat ∧ dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
          ptsToUninit dst n.toNat ∗ ptsTo src .full bs
      | _ => ⌜False⌝)
    (fun xs rs => match xs, rs with
      | [dst, src, _], [ret] => ⌜ret = dst⌝ ∗ ptsTo dst .full bs ∗ ptsTo src .full bs
      | _, _ => ⌜False⌝)

end -- public section

/-! ## 2. Private Arithmetic, Shallow World, and Stack-Reclamation Helpers -/

private theorem bvIns_abcc :
    bvInsertBits 48 16
      (bvInsertBits 32 16
        (bvInsertBits 16 16 (0x000000000000cefd#64 : BitVec 64) 0x0000000000008461#64)
        0x0000000000007711#64)
      0x000000000000abcc#64 = 0xabcc77118461cefd#64 := by decide

private theorem bvIns_100m :
    bvInsertBits 16 16 (0x0000e100#32 : BitVec 32) 0x000005f5#32 = 100000000#32 := by decide

private theorem bvIns_div1m_v1 :
    bvInsertBits 16 16 (0x0000de83#32 : BitVec 32) 0x0000431b#32 = 0x431bde83#32 := by decide

private theorem bvIns_1m :
    bvInsertBits 16 16 (0x00004240#32 : BitVec 32) 0x0000000f#32 = 1000000#32 := by decide

private theorem bvIns_div10k_v1 :
    bvInsertBits 16 16 (0x00001759#32 : BitVec 32) 0x0000d1b7#32 = 0xd1b71759#32 := by decide

private theorem bvIns_dbe6 :
    bvInsertBits 48 16
      (bvInsertBits 32 16
        (bvInsertBits 16 16 (0x000000000000d5bf#64 : BitVec 64) 0x000000000000bded#64)
        0x000000000000fece#64)
      0x000000000000dbe6#64 = 0xdbe6fecebdedd5bf#64 := by decide

private theorem bvIns_9999999999 :
    bvInsertBits 32 16
      (bvInsertBits 16 16 (0x000000000000e3ff#64 : BitVec 64) 0x000000000000540b#64)
      0x0000000000000002#64 = 9999999999#64 := by decide

private theorem arm64V4Arch_symAddr_eq (e : Arm64EnvCtx) (s : SymId) :
    arm64V4Arch.symAddr e s = e.symAddr s := rfl

private theorem bv32_trunc64_zext32 (x : BitVec 32) : (x.zeroExtend 64).truncate 32 = x := by bv_omega
private theorem bv16_trunc64_zext16 (x : BitVec 16) : (x.zeroExtend 64).truncate 16 = x := by bv_omega

private theorem evalBinOp_mulhU_64 (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b =
      BitVec.truncate 64 ((BitVec.zeroExtend 128 a * BitVec.zeroExtend 128 b) >>> 64) := by
  simp only [evalBinOp, W.bits]
  apply BitVec.eq_of_toNat_eq
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have hmul : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
    _ = 2 ^ 128 := by decide
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by omega : a.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt (by omega : b.toNat < 2 ^ 128),
    Nat.mod_eq_of_lt hmul]

private theorem mulhU64_ofNat_div100m {m : Nat} (hm : m < 10000000000) :
    BitVec.ofNat W.w64.bits ((BitVec.ofNat 64 m).toNat * (0xabcc77118461cefd#64).toNat / 2 ^ W.w64.bits) >>> 26 =
      BitVec.ofNat 64 (m / 100000000) := by
  change evalBinOp .mulhU .w64 (BitVec.ofNat 64 m) 0xabcc77118461cefd#64 >>> 26 = _
  rw [evalBinOp_mulhU_64]
  exact bv_umulh_div100m_u34 hm

private theorem mulhU64_ofNat_div10e10 (val : BitVec 64) :
    BitVec.ofNat W.w64.bits (val.toNat * (0xdbe6fecebdedd5bf#64).toNat / 2 ^ W.w64.bits) >>> 33 =
      BitVec.ofNat 64 (val.toNat / 10000000000) := by
  change evalBinOp .mulhU .w64 val 0xdbe6fecebdedd5bf#64 >>> 33 = _
  rw [evalBinOp_mulhU_64]
  exact bv_umulh_div10e10 val

private theorem uninit_split_sso {sretPtr : BitVec 64} {n : Nat} (hn : n ≤ 22) :
    ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 1 ∗
       ptsToUninit (sretPtr + 1#64) n ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (n + 1)) 1 ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 (n + 2)) (22 - n)) := by
  have s0 := ptsToUninit_add (addr := sretPtr) (m := 1) (n := 23) (by omega)
  have s1 := ptsToUninit_add (addr := sretPtr + 1#64) (m := n) (n := 23 - n) (by omega)
  have s2 := ptsToUninit_add (addr := sretPtr + 1#64 + BitVec.ofNat 64 n) (m := 1) (n := 22 - n) (by omega)
  have ha1 : sretPtr + 1#64 + BitVec.ofNat 64 n = sretPtr + BitVec.ofNat 64 (n + 1) := by bv_omega
  have ha2 : sretPtr + BitVec.ofNat 64 (n + 1) + 1#64 = sretPtr + BitVec.ofNat 64 (n + 2) := by bv_omega
  rw [ha1] at s2; rw [ha2] at s2
  rw [show (24 : Nat) = 1 + 23 by omega, s0, show (23 : Nat) = n + (23 - n) by omega, s1,
      ha1, show 23 - n = 1 + (22 - n) by omega, s2]

private theorem join_u16_ptsTo {a : BitVec 64} {d : Nat} {bs : List (BitVec 8)}
    (hd : d < 100) (h264 : 2 + bs.length ≤ 2 ^ 64) :
    (ptsTo a .full (AsmCore.leBytes16 (twoDigitU16 d)) ∗ ptsTo (a + 2#64) .full bs) =
      ptsTo a .full (twoDigitBytes d ++ bs) := by
  rw [leBytes16_twoDigitU16 d hd]
  have h := ptsTo_append (addr := a) (dq := .full) (bs1 := twoDigitBytes d) (bs2 := bs)
    (by simp [twoDigitBytes]; omega)
  simpa [twoDigitBytes] using h.symm

private abbrev sepWorld : ShallowState SepProp SepProp := shallowStateOfSep

private theorem sepWorld_interp (m : MemState) (u : SepProp) :
    Shallow.interpWorld sepWorld ⟨m, u⟩ = (Shallow.interp m ∗ u) := rfl

/-- Single-origin read-only `MemState` for the 200-byte `__digits_base_10` lookup table. -/
private def digitsTblMem (tblAddr : BitVec 64) : MemState where
  origins := [some ⟨.immut .discarded, ⟨tblAddr, 200⟩⟩]
  bytes := fun i => match i with | 0 => std_1_itoa_digits_base_10Atom.bytes | _ => []

private theorem digitsTblMem_wellSized (tblAddr : BitVec 64) :
    (digitsTblMem tblAddr).WellSized := by
  intro i o ho; match i with
  | 0 => simp [digitsTblMem] at ho; subst ho; exact digits_base_10_bytes_len
  | _ + 1 => simp [digitsTblMem] at ho

private theorem wpOps_load_digits_world
    {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {tblAddr : BitVec 64} {u F : SepProp} {addrVar : VarId} {d : Nat}
    (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64) (hd : d < 100)
    (hAddr : (envGet env addrVar).as64 = tblAddr + BitVec.ofNat 64 (2 * d))
    (hCont : (Shallow.interpWorld sepWorld ⟨digitsTblMem tblAddr, u⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (.int .w16 (twoDigitU16 d) :: env) k) :
    (Shallow.interpWorld sepWorld ⟨digitsTblMem tblAddr, u⟩ ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w16 addrVar :: rest) env k := by
  have hRes : Resolves (digitsTblMem tblAddr).origins (tblAddr + BitVec.ofNat 64 (2 * d)) 2 ⟨0, 2 * d, 2⟩ :=
    ⟨rfl, ⟨.immut .discarded, ⟨tblAddr, 200⟩⟩, rfl, htbl, by dsimp; omega, rfl⟩
  refine wpOps_cons_load_world_erased (stSpec := sepWorld) (ws := ⟨digitsTblMem tblAddr, u⟩)
    (w := .w16) (s := ⟨0, 2 * d, 2⟩) hAddr hRes (digitsTblMem_wellSized tblAddr) ?_
  have hLd : (digitsTblMem tblAddr).loadVal .w16 ⟨0, 2 * d, 2⟩ = .int .w16 (twoDigitU16 d) := by
    simp only [MemState.loadVal, MemState.readSlice, digitsTblMem, digits_base_10_slice d hd]
    rw [← leBytes16_twoDigitU16 d hd, val_decodeLE_w16]
  rw [hLd]; exact hCont

private theorem wpOps_cons_call_eq {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {args : List Val}
    {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P : SepProp} {spec : V4CallSpec SepProp}
    (hArgs : envGetList env argVars = args)
    (hCall : envCtx.calls sym cc spec)
    (hRest : ∀ retVals : List Val, (P ∗ spec.post args retVals) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest (retVals.reverse ++ env) k) :
    (spec.pre args ∗ P) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.call sym cc argVars :: rest) env k := by
  refine wpOps_call_erased_rule arm64V4Arch envCtx cfg ab onExit hCall
    (by rw [hArgs]; exact Entails.refl _) fun rets => ?_
  rw [hArgs]
  exact Entails.trans (Entails.of_eq (sepConj_comm _ _)) (hRest rets)

private theorem bupd_reclaim_alloca4 {a : BitVec 64} {bs : Bytes} {off mid total : Nat}
    (hmid : bs.length ≤ mid) (htot : off + mid + 1 = total) :
    (ptsToUninit a off ∗ ptsTo (a + BitVec.ofNat 64 off) .full bs ∗
     ptsToUninit (a + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length) (mid - bs.length) ∗
     ptsToUninit (a + BitVec.ofNat 64 (off + mid)) 1) ⊢ |==> ptsToUninit a total := by
  have h1 := bupd_reclaim_merge (L := AtomSep.IPM.instIpmLogicAtomSep)
    (bupd_reclaim_ptsTo (a + BitVec.ofNat 64 off) bs)
    (bupd_reclaim_uninit (a + BitVec.ofNat 64 off + BitVec.ofNat 64 bs.length) (mid - bs.length))
    rfl (by omega : bs.length + (mid - bs.length) = mid)
  have h2 := bupd_reclaim_merge (L := AtomSep.IPM.instIpmLogicAtomSep) h1
    (bupd_reclaim_uninit (a + BitVec.ofNat 64 (off + mid)) 1)
    (by bv_omega) (rfl : mid + 1 = mid + 1)
  have h3 := bupd_reclaim_merge (L := AtomSep.IPM.instIpmLogicAtomSep)
    (bupd_reclaim_uninit a off) h2 rfl (by omega : off + (mid + 1) = total)
  dsimp only [AtomSep.IPM.IpmLogic.Entails, AtomSep.IPM.IpmLogic.sepConj,
    AtomSep.IPM.IpmLogic.ptsTo, AtomSep.IPM.IpmLogic.ptsToUninit, AtomSep.IPM.IpmLogic.bupd] at h3
  exact Entails.trans (by sep_perm) h3

/-! ## 3. `std::to_string(int)` (`toStringInt_l1`) Body WP Proof -/

private theorem toStringInt_v4_tail
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr : BitVec 64} {val : BitVec 32}
    (hcall_mc : envCtx.calls 1 2 (toStringMemcpyV4Spec (decimalBytesInt32 val)))
    (hab : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToUninit sretPtr 24 ∗
     ptsToUninit (ab 0) 4 ∗
     ptsTo (ab 0 + 4#64) .full (decimalBytesInt32 val) ∗
     ptsToUninit (ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
       (11 - (decimalBytesInt32 val).length) ∗
     ptsToUninit (ab 0 + 15#64) 1) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringInt_l1 ab
        (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun out _ => onExit out)
        5 [.int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 (decimalBytesInt32 val).length)] := by
  obtain ⟨hlen_lo, hlen_hi⟩ := decimalBytesInt32_length_bounds val
  have hgt22 : (22#64).ule (BitVec.ofNat 64 (decimalBytesInt32 val).length) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (decimalBytesInt32 val).length < 2 ^ 64)]
    exact decide_eq_false (by omega)
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_steps
  rw [hgt22]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- Block 6: store SSO length tag byte at `sretPtr`
  rw [uninit_split_sso (sretPtr := sretPtr) (n := (decimalBytesInt32 val).length) (by omega)]
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit sretPtr 1 ∗ _) (by sep_perm) ?_
  wp_erased_store; wp_erased_steps
  -- Block 8: call `memcpy(sretPtr + 1, ab 0 + 4, len)`
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hlen_toNat : (BitVec.ofNat 64 (decimalBytesInt32 val).length).toNat = (decimalBytesInt32 val).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Entails.trans (Q := (toStringMemcpyV4Spec (decimalBytesInt32 val)).pre
      [.int .w64 (sretPtr + 1#64), .int .w64 (ab 0 + 4#64),
       .int .w64 (BitVec.ofNat 64 (decimalBytesInt32 val).length)] ∗
      (ptsTo sretPtr .full [BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 (decimalBytesInt32 val).length) <<< 1)] ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 1)) 1 ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 2))
         (22 - (decimalBytesInt32 val).length) ∗
       ptsToUninit (ab 0) 4 ∗
       ptsToUninit (ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
         (11 - (decimalBytesInt32 val).length) ∗
       ptsToUninit (ab 0 + 15#64) 1))
    (by simp only [toStringMemcpyV4Spec, mkV4GprSpec, matchGprList, hlen_toNat]
        exact Entails.trans (pure_sepConj_intro_left
          (φ := True ∧
            (sretPtr + 1#64).toNat + (decimalBytesInt32 val).length ≤ 2 ^ 64 ∧
            (ab 0 + 4#64).toNat + (decimalBytesInt32 val).length ≤ 2 ^ 64)
          ⟨trivial, by bv_omega, by bv_omega⟩ (Entails.refl _)) (by sep_perm)) ?_
  refine wpOps_cons_call_eq (by simp [envGetList, envGet]) hcall_mc fun rets => ?_
  simp only [toStringMemcpyV4Spec, mkV4GprSpec, matchGprList]
  rw [sepConj_comm]
  refine matchGprList_sep_elim1 (Q := fun rs =>
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _ (rs.reverse ++ _) _)
      fun ret => ?_
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  refine Entails.trans (Q := ⌜ret = sretPtr + 1#64⌝ ∗ _) (by sep_perm)
    (pure_sepConj_elim_left fun hret => ?_)
  subst hret
  wp_erased_pure
  -- Store NUL terminator at `sretPtr + 1 + len`
  have hnul_addr : sretPtr + 1#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length =
      sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 1) := by bv_omega
  refine Entails.trans (Q := ptsToUninit (sretPtr + 1#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length) 1 ∗ _)
    (by rw [hnul_addr]; sep_perm) ?_
  wp_erased_store; wp_erased_steps
  -- Pack `LibcxxStringSsoAt` and reclaim 16-byte stack alloca
  rw [bv32_sso_tag_lsl1, hnul_addr]
  have hsso :
      (ptsTo sretPtr .full [BitVec.ofNat 8 ((decimalBytesInt32 val).length * 2)] ∗
       ptsTo (sretPtr + 1#64) .full (decimalBytesInt32 val) ∗
       ptsTo (sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 1)) .full [0#8] ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesInt32 val).length + 2))
         (22 - (decimalBytesInt32 val).length)) ⊢
      LibcxxStringSsoAt sretPtr (decimalBytesInt32 val) := by
    unfold LibcxxStringSsoAt ptsToU8
    exact pure_sepConj_intro_left (by omega) (Entails.refl _)
  refine Entails.trans (Q :=
      (ptsToUninit (ab 0) 4 ∗
       ptsTo (ab 0 + 4#64) .full (decimalBytesInt32 val) ∗
       ptsToUninit (ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
         (11 - (decimalBytesInt32 val).length) ∗
       ptsToUninit (ab 0 + 15#64) 1) ∗
      LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))
    (Entails.trans (by sep_perm) (sepConj_mono_right _ hsso)) ?_
  refine Entails.trans (sepConj_mono_left _
    (bupd_reclaim_alloca4 (a := ab 0) (off := 4) (mid := 11) (total := 16) (by omega) rfl)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  dsimp only [matchGprList, toStringInt_l1, allocaRes, allocaResAux]
  exact Entails.trans (pure_sepConj_intro_left hab (Entails.refl _)) (by sep_perm)

private theorem toStringInt_v4_b2
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr dst : BitVec 64} {val uval : BitVec 32}
    {hd_prefix : List (BitVec 8)}
    (hcall_b10 : envCtx.calls 0 1 (toStringBase10V4Spec uval))
    (hcall_mc : envCtx.calls 1 2 (toStringMemcpyV4Spec (decimalBytesInt32 val)))
    (hab : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hdst_ge : dst = ab 0 + 4#64 + BitVec.ofNat 64 hd_prefix.length)
    (hpref_le : hd_prefix.length ≤ 1)
    (hdec : decimalBytesInt32 val = hd_prefix ++ decimalBytesNat uval.toNat) :
    (ptsToUninit sretPtr 24 ∗
     ptsToUninit (ab 0) 4 ∗
     ptsTo (ab 0 + 4#64) .full hd_prefix ∗
     ptsToUninit dst 10 ∗
     ptsToUninit (dst + 10#64) (1 - hd_prefix.length) ∗
     ptsToUninit (ab 0 + 15#64) 1) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringInt_l1 ab
        (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun out _ => onExit out)
        2 [.int .w64 (ab 0 + 15#64), .int .w64 dst,
           .int .w64 (uval.zeroExtend 64), .int .w64 sretPtr] := by
  have hdiff : (ab 0 + 15#64) - dst = BitVec.ofNat 64 (11 - hd_prefix.length) := by
    rw [hdst_ge]; bv_omega
  have hsgt : (!(ab 0 + 15#64 - dst - 9#64 == 0#64) &&
      !((ab 0 + 15#64 - dst - 9#64).slt 0#64 != evalOvfPred .subS .w64 (ab 0 + 15#64 - dst) 9#64)) = true := by
    rw [hdiff]; have : hd_prefix.length = 0 ∨ hd_prefix.length = 1 := by omega
    rcases this with h | h <;> rw [h] <;> decide
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_steps
  -- Block 4: call `__base_10_u32(dst, uval.zeroExtend 64)`
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have htr : (uval.zeroExtend 64).truncate 32 = uval := by bv_omega
  have hdst_wrap : dst.toNat + 10 ≤ 2 ^ 64 := by rw [hdst_ge]; bv_omega
  refine Entails.trans (Q := (toStringBase10V4Spec uval).pre [.int .w64 dst, .int .w64 (uval.zeroExtend 64)] ∗
      (ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗
       ptsTo (ab 0 + 4#64) .full hd_prefix ∗
       ptsToUninit (dst + 10#64) (1 - hd_prefix.length) ∗
       ptsToUninit (ab 0 + 15#64) 1))
    (by simp only [toStringBase10V4Spec, mkV4GprSpec, matchGprList]
        exact Entails.trans (pure_sepConj_intro_left
          (φ := (uval.zeroExtend 64).truncate 32 = uval ∧ dst.toNat + 10 ≤ 2 ^ 64)
          ⟨htr, hdst_wrap⟩ (Entails.refl _)) (by sep_perm)) ?_
  refine wpOps_cons_call_eq (by simp [envGetList, envGet]) hcall_b10 fun rets => ?_
  simp only [toStringBase10V4Spec, mkV4GprSpec, matchGprList]
  rw [sepConj_comm]
  refine matchGprList_sep_elim1 (Q := fun rs =>
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _ (rs.reverse ++ _) _)
      fun ret => ?_
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  refine Entails.trans (Q := ⌜ret = dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length⌝ ∗ _)
    (by sep_perm) (pure_sepConj_elim_left fun hret => ?_)
  subst hret
  wp_erased_steps
  have hulen_le : (decimalBytesNat uval.toNat).length ≤ 10 :=
    decimalBytesNat_u32_length_le uval.toNat uval.isLt
  have htot_len : (decimalBytesInt32 val).length = hd_prefix.length + (decimalBytesNat uval.toNat).length := by
    rw [hdec, List.length_append]
  have hsub_len : dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length - (ab 0 + 4#64) =
      BitVec.ofNat 64 (decimalBytesInt32 val).length := by
    rw [hdst_ge, htot_len]; bv_omega
  have hovf : decide (2 ^ 64 ≤ (BitVec.ofNat 64 (decimalBytesInt32 val).length).toNat + (9#64 : BitVec 64).toNat) = false :=
    bv64_addU_ovf_false (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (decimalBytesInt32 val).length < 2 ^ 64)]
      omega)
  simp only [evalOvfPred, W.bits, hsub_len, hovf, Bool.false_eq_true, ↓reduceIte]
  have hjoin_bytes :
      (ptsTo (ab 0 + 4#64) .full hd_prefix ∗ ptsTo dst .full (decimalBytesNat uval.toNat)) =
      ptsTo (ab 0 + 4#64) .full (decimalBytesInt32 val) := by
    rw [hdec, hdst_ge]; exact (ptsTo_append (by omega)).symm
  have hjoin_uninit :
      (ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length)
          (10 - (decimalBytesNat uval.toNat).length) ∗
       ptsToUninit (dst + 10#64) (1 - hd_prefix.length)) =
      ptsToUninit (ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
        (11 - (decimalBytesInt32 val).length) := by
    have ha1 : dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length =
        ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length := by
      rw [hdst_ge, htot_len]; bv_omega
    have ha2 : ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length +
        BitVec.ofNat 64 (10 - (decimalBytesNat uval.toNat).length) = dst + 10#64 := by
      rw [hdst_ge, htot_len]; bv_omega
    rw [ha1]
    have s := ptsToUninit_add (addr := ab 0 + 4#64 + BitVec.ofNat 64 (decimalBytesInt32 val).length)
      (m := 10 - (decimalBytesNat uval.toNat).length) (n := 1 - hd_prefix.length) (by omega)
    rw [ha2] at s
    rw [← s, show 10 - (decimalBytesNat uval.toNat).length + (1 - hd_prefix.length) =
      11 - (decimalBytesInt32 val).length by omega]
  refine Entails.trans (Q :=
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗
      (ptsTo (ab 0 + 4#64) .full hd_prefix ∗ ptsTo dst .full (decimalBytesNat uval.toNat)) ∗
      (ptsToUninit (dst + BitVec.ofNat 64 (decimalBytesNat uval.toNat).length)
          (10 - (decimalBytesNat uval.toNat).length) ∗
        ptsToUninit (dst + 10#64) (1 - hd_prefix.length)) ∗
      ptsToUninit (ab 0 + 15#64) 1) (by sep_perm) ?_
  rw [hjoin_bytes, hjoin_uninit]
  exact toStringInt_v4_tail hcall_mc hab hsret

public section

/-- Complete ProofLib V4 `Shallow` body WP theorem for `toStringInt_l1`
    (`std::__1::to_string(int)`). Arguments match `toStringInt_cc`: `[x0, x8 (sretPtr)]`. -/
theorem toStringInt_wpFnTerm
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {x0 sretPtr : BitVec 64} {val : BitVec 32}
    (hx0 : x0.truncate 32 = val)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 16 ≤ 2 ^ 64)
    (hab_al : (ab 0).toNat % 16 = 0)
    (hcall_b10 : ∀ u : BitVec 32, envCtx.calls 0 1 (toStringBase10V4Spec u))
    (hcall_mc : envCtx.calls 1 2 (toStringMemcpyV4Spec (decimalBytesInt32 val))) :
    (ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 16) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringInt_l1 ab
        (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun rets => |==> (allocaRes toStringInt_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesInt32 val))))
        (fun out _ => onExit out) [.int .w64 x0, .int .w64 sretPtr] := by
  have h16 : ptsToUninit (ab 0) 16 =
      (ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 4#64) 11 ∗ ptsToUninit (ab 0 + 15#64) 1) := by
    have s1 := ptsToUninit_add (addr := ab 0) (m := 4) (n := 12) (by omega)
    have s2 := ptsToUninit_add (addr := ab 0 + 4#64) (m := 11) (n := 1) (by omega)
    rw [show ab 0 + 4#64 + 11#64 = ab 0 + 15#64 by bv_omega] at s2
    change ptsToUninit (ab 0) (4 + 12) = _; rw [s1, show (12 : Nat) = 11 + 1 by omega, s2]
  refine Entails.trans (Q := ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗
      ptsToUninit (ab 0 + 4#64) 11 ∗ ptsToUninit (ab 0 + 15#64) 1) (by rw [← h16]; sep_perm) ?_
  wp_erased_enter; wp_erased_steps
  rw [hx0, BitVec.zero_or, bv64_zext32_and_msb_eq_zero]
  by_cases hmsb : val.msb = false
  · -- Non-negative
    rw [hmsb]; simp only [Bool.not_false, ↓reduceIte, BitVec.zero_or,
      show ab 0 + 4#64 + 11#64 = ab 0 + 15#64 by bv_omega]
    have hdec_eq : decimalBytesInt32 val = [] ++ decimalBytesNat val.toNat := by
      unfold decimalBytesInt32
      have : ¬ val.toInt < 0 := by rw [bv32_toInt_neg_iff_msb, hmsb]; decide
      simp [this]
    have h11 : ptsToUninit (ab 0 + 4#64) 11 =
        (ptsToUninit (ab 0 + 4#64) 10 ∗ ptsToUninit (ab 0 + 4#64 + 10#64) 1) :=
      ptsToUninit_add (addr := ab 0 + 4#64) (m := 10) (n := 1) (by omega)
    refine Entails.trans (Q :=
        ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full [] ∗
        ptsToUninit (ab 0 + 4#64) 10 ∗
        ptsToUninit (ab 0 + 4#64 + 10#64) (1 - ([] : List (BitVec 8)).length) ∗
        ptsToUninit (ab 0 + 15#64) 1)
      (by rw [ptsTo_nil, show 1 - ([] : List (BitVec 8)).length = 1 by decide, h11, emp_sepConj]; sep_perm) ?_
    exact toStringInt_v4_b2 (hcall_b10 val) hcall_mc hab hsret (by simp) (by decide) hdec_eq
  · -- Negative
    have hmsbT : val.msb = true := by cases h : val.msb <;> simp_all
    rw [hmsbT]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h11 : ptsToUninit (ab 0 + 4#64) 11 =
        (ptsToUninit (ab 0 + 4#64) 1 ∗ ptsToUninit (ab 0 + 5#64) 10) := by
      have s := ptsToUninit_add (addr := ab 0 + 4#64) (m := 1) (n := 10) (by omega)
      rw [show ab 0 + 4#64 + 1#64 = ab 0 + 5#64 by bv_omega] at s; exact s
    refine Entails.trans (Q := ptsToUninit (ab 0 + 4#64) 1 ∗ ptsToUninit sretPtr 24 ∗
        ptsToUninit (ab 0) 4 ∗ ptsToUninit (ab 0 + 5#64) 10 ∗ ptsToUninit (ab 0 + 15#64) 1)
      (by rw [h11]; sep_perm) ?_
    apply wpBlockTerm_enter rfl
    dsimp only [List.reverse, List.reverseAux]
    wp_erased_pure; wp_erased_store; wp_erased_steps
    have hor1 : (ab 0 + 4#64 ||| 1#64) = ab 0 + 5#64 := by
      rw [bv64_align4_or_1 (by bv_omega)]; bv_omega
    have hdec_eq : decimalBytesInt32 val = [0x2d#8] ++ decimalBytesNat (0#32 - val).toNat := by
      unfold decimalBytesInt32
      have hlt0 : val.toInt < 0 := (bv32_toInt_neg_iff_msb val).mpr hmsbT
      simp only [hlt0, ↓reduceIte, ← bv32_neg_toNat_of_msb hmsbT, List.singleton_append]
    simp only [BitVec.zero_or, show BitVec.truncate 32 (BitVec.zeroExtend 64 val) = val by bv_omega,
      hor1, show ab 0 + 4#64 + 11#64 = ab 0 + 15#64 by bv_omega]
    refine Entails.trans (Q :=
        ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 4 ∗ ptsTo (ab 0 + 4#64) .full [0x2d#8] ∗
        ptsToUninit (ab 0 + 5#64) 10 ∗
        ptsToUninit (ab 0 + 5#64 + 10#64) (1 - ([0x2d#8] : List (BitVec 8)).length) ∗
        ptsToUninit (ab 0 + 15#64) 1)
      (by rw [show 1 - ([0x2d#8] : List (BitVec 8)).length = 0 by decide, ptsToUninit_zero]; sep_perm) ?_
    exact toStringInt_v4_b2 (hcall_b10 (0#32 - val)) hcall_mc hab hsret (by simp; bv_omega) (by decide) hdec_eq

end -- public section

/-! ## 4. `std::to_string(unsigned long)` (`toStringSize_l1`) Body WP Proof -/

private theorem toStringSize_v4_tail
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {sretPtr : BitVec 64} {val : BitVec 64}
    (hcall_mc : envCtx.calls 2 2 (toStringMemcpyV4Spec (decimalBytesNat val.toNat)))
    (hab : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToUninit sretPtr 24 ∗
     ptsToUninit (ab 0) 11 ∗
     ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) ∗
     ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
       (20 - (decimalBytesNat val.toNat).length) ∗
     ptsToUninit (ab 0 + 31#64) 1) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringSize_l1 ab
        (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun out _ => onExit out)
        6 [.int .w64 (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length),
           .int .w64 sretPtr] := by
  have hlen_lo : 1 ≤ (decimalBytesNat val.toNat).length := decimalBytesNat_length_ge_one _
  have hlen_hi : (decimalBytesNat val.toNat).length ≤ 20 := decimalBytesNat_u64_length_le _ val.isLt
  have hdiff : ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length - (ab 0 + 11#64) =
      BitVec.ofNat 64 (decimalBytesNat val.toNat).length := by bv_omega
  have hovf : decide (2 ^ 64 ≤ (BitVec.ofNat 64 (decimalBytesNat val.toNat).length).toNat + (9#64 : BitVec 64).toNat) = false :=
    bv64_addU_ovf_false (by
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : (decimalBytesNat val.toNat).length < 2 ^ 64)]
      omega)
  have hgt22 : (22#64).ule (BitVec.ofNat 64 (decimalBytesNat val.toNat).length) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (decimalBytesNat val.toNat).length < 2 ^ 64)]
    exact decide_eq_false (by omega)
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_steps
  simp only [evalOvfPred, W.bits, hdiff, hovf, Bool.false_eq_true, ↓reduceIte]
  -- Block 7
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_steps
  rw [hgt22]; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  -- Block 8: store SSO length tag byte at `sretPtr`
  rw [uninit_split_sso (sretPtr := sretPtr) (n := (decimalBytesNat val.toNat).length) (by omega)]
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit sretPtr 1 ∗ _) (by sep_perm) ?_
  wp_erased_store; wp_erased_steps
  -- Block 10: call `memcpy(sretPtr + 1, ab 0 + 11, len)`
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have hlen_toNat : (BitVec.ofNat 64 (decimalBytesNat val.toNat).length).toNat = (decimalBytesNat val.toNat).length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine Entails.trans (Q := (toStringMemcpyV4Spec (decimalBytesNat val.toNat)).pre
      [.int .w64 (sretPtr + 1#64), .int .w64 (ab 0 + 11#64),
       .int .w64 (BitVec.ofNat 64 (decimalBytesNat val.toNat).length)] ∗
      (ptsTo sretPtr .full [BitVec.truncate 8 (BitVec.truncate 32 (BitVec.ofNat 64 (decimalBytesNat val.toNat).length) <<< 1)] ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 1)) 1 ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 2))
         (22 - (decimalBytesNat val.toNat).length) ∗
       ptsToUninit (ab 0) 11 ∗
       ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
         (20 - (decimalBytesNat val.toNat).length) ∗
       ptsToUninit (ab 0 + 31#64) 1))
    (by simp only [toStringMemcpyV4Spec, mkV4GprSpec, matchGprList, hlen_toNat]
        exact Entails.trans (pure_sepConj_intro_left
          (φ := True ∧
            (sretPtr + 1#64).toNat + (decimalBytesNat val.toNat).length ≤ 2 ^ 64 ∧
            (ab 0 + 11#64).toNat + (decimalBytesNat val.toNat).length ≤ 2 ^ 64)
          ⟨trivial, by bv_omega, by bv_omega⟩ (Entails.refl _)) (by sep_perm)) ?_
  refine wpOps_cons_call_eq (by simp [envGetList, envGet]) hcall_mc fun rets => ?_
  simp only [toStringMemcpyV4Spec, mkV4GprSpec, matchGprList]
  rw [sepConj_comm]
  refine matchGprList_sep_elim1 (Q := fun rs =>
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _ (rs.reverse ++ _) _)
      fun ret => ?_
  dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
  refine Entails.trans (Q := ⌜ret = sretPtr + 1#64⌝ ∗ _) (by sep_perm)
    (pure_sepConj_elim_left fun hret => ?_)
  subst hret
  wp_erased_pure
  -- Store NUL terminator at `sretPtr + 1 + len`
  have hnul_addr : sretPtr + 1#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length =
      sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 1) := by bv_omega
  refine Entails.trans (Q := ptsToUninit (sretPtr + 1#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length) 1 ∗ _)
    (by rw [hnul_addr]; sep_perm) ?_
  wp_erased_store; wp_erased_steps
  -- Pack `LibcxxStringSsoAt` and reclaim 32-byte stack alloca
  rw [bv32_sso_tag_lsl1, hnul_addr]
  have hsso :
      (ptsTo sretPtr .full [BitVec.ofNat 8 ((decimalBytesNat val.toNat).length * 2)] ∗
       ptsTo (sretPtr + 1#64) .full (decimalBytesNat val.toNat) ∗
       ptsTo (sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 1)) .full [0#8] ∗
       ptsToUninit (sretPtr + BitVec.ofNat 64 ((decimalBytesNat val.toNat).length + 2))
         (22 - (decimalBytesNat val.toNat).length)) ⊢
      LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat) := by
    unfold LibcxxStringSsoAt ptsToU8
    exact pure_sepConj_intro_left (by omega) (Entails.refl _)
  refine Entails.trans (Q :=
      (ptsToUninit (ab 0) 11 ∗
       ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) ∗
       ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
         (20 - (decimalBytesNat val.toNat).length) ∗
       ptsToUninit (ab 0 + 31#64) 1) ∗
      LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))
    (Entails.trans (by sep_perm) (sepConj_mono_right _ hsso)) ?_
  refine Entails.trans (sepConj_mono_left _
    (bupd_reclaim_alloca4 (a := ab 0) (off := 11) (mid := 20) (total := 32) (by omega) rfl)) ?_
  refine Entails.trans (bupd_frame_r _ _) (bupd_mono ?_)
  dsimp only [matchGprList, toStringSize_l1, allocaRes, allocaResAux]
  exact Entails.trans (pure_sepConj_intro_left hab (Entails.refl _)) (by sep_perm)

private theorem toStringSize_v4_b5
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {tblAddr sretPtr dst : BitVec 64} {val : BitVec 64} {m : Nat} {hd_prefix : List (BitVec 8)}
    (hsym1 : envCtx.symAddr 1 = tblAddr)
    (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hcall_mc : envCtx.calls 2 2 (toStringMemcpyV4Spec (decimalBytesNat val.toNat)))
    (hab : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hm : m < 10000000000)
    (hdst : dst = ab 0 + 11#64 + BitVec.ofNat 64 hd_prefix.length)
    (hpref_le : hd_prefix.length ≤ 10)
    (hdec : decimalBytesNat val.toNat = hd_prefix ++ tenDigitBytes m) :
    (Shallow.interpWorld sepWorld
      ⟨digitsTblMem tblAddr,
       ptsToUninit sretPtr 24 ∗
       ptsToUninit (ab 0) 11 ∗
       ptsTo (ab 0 + 11#64) .full hd_prefix ∗
       ptsToUninit dst 10 ∗
       ptsToUninit (dst + 10#64) (10 - hd_prefix.length) ∗
       ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp) ⊢
      wpBlockTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringSize_l1 ab
        (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun out _ => onExit out)
        5 [.int .w64 dst, .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 m)] := by
  let r1 := m % 100000000
  let r2 := r1 % 1000000
  let r3 := r2 % 10000
  have hr1_lt : r1 < 100000000 := by omega
  have hr2_lt : r2 < 1000000 := by omega
  have hr3_lt : r3 < 10000 := by omega
  have hd0 : m / 100000000 < 100 := by omega
  have hd1 : r1 / 1000000 < 100 := by omega
  have hd2 : r2 / 10000 < 100 := by omega
  have hd3 : r3 / 100 < 100 := by omega
  have hd4 : r3 % 100 < 100 := by omega
  have hdst_wrap : dst.toNat + 10 ≤ 2 ^ 64 := by rw [hdst]; bv_omega
  have hdst_split : ptsToUninit dst 10 =
      (ptsToUninit dst 2 ∗ ptsToUninit (dst + 2#64) 2 ∗ ptsToUninit (dst + 4#64) 2 ∗
       ptsToUninit (dst + 6#64) 2 ∗ ptsToUninit (dst + 8#64) 2) := by
    have s0 := ptsToUninit_add (addr := dst) (m := 2) (n := 8) (by omega)
    have s1 := ptsToUninit_add (addr := dst + 2#64) (m := 2) (n := 6) (by bv_omega)
    have s2 := ptsToUninit_add (addr := dst + 4#64) (m := 2) (n := 4) (by bv_omega)
    have s3 := ptsToUninit_add (addr := dst + 6#64) (m := 2) (n := 2) (by bv_omega)
    rw [show dst + 2#64 + 2#64 = dst + 4#64 by bv_omega] at s1
    rw [show dst + 4#64 + 2#64 = dst + 6#64 by bv_omega] at s2
    rw [show dst + 6#64 + 2#64 = dst + 8#64 by bv_omega] at s3
    change ptsToUninit dst (2 + 8) = _
    rw [s0, show (8 : Nat) = 2 + 6 by omega, s1, show (6 : Nat) = 2 + 4 by omega, s2,
        show (4 : Nat) = 2 + 2 by omega, s3]
  have h128_abcc : BitVec.zeroExtend 128 0xabcc77118461cefd#64 = 0xabcc77118461cefd#128 := rfl
  have humul := bv_umulh_div100m_u34 hm
  have h100m_sub : BitVec.ofNat 64 m - BitVec.ofNat 64 (m / 100000000) * 100000000#64 =
      BitVec.ofNat 64 r1 := bv_msub64_100m hm
  -- Step block 5: UMULH + 5 × (Shallow RO table load + u16 store into `dst`)
  apply wpBlockTerm_enter rfl
  dsimp only [List.reverse, List.reverseAux]
  wp_erased_pure
  have h100m_zext : BitVec.zeroExtend 64 100000000#32 = 100000000#64 := rfl
  have hdiv1m_zext : BitVec.zeroExtend 64 0x431bde83#32 = 0x431bde83#64 := rfl
  have hdiv10k_zext : BitVec.zeroExtend 64 0xd1b71759#32 = 0xd1b71759#64 := rfl
  -- Pair 0: `m / 100000000` → `dst + 0`
  refine wpOps_load_digits_world (tblAddr := tblAddr) htbl hd0
    (by simp [envGet, Val.as64, arm64V4Arch_symAddr_eq, hsym1, evalBinOp_mulhU_64, bvIns_abcc, h128_abcc, humul, bv64_shl1_ofNat hd0]) ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit dst 2 ∗
      (Shallow.interpWorld sepWorld ⟨digitsTblMem tblAddr,
        ptsToUninit (dst + 2#64) 2 ∗ ptsToUninit (dst + 4#64) 2 ∗
        ptsToUninit (dst + 6#64) 2 ∗ ptsToUninit (dst + 8#64) 2 ∗
        ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsTo (ab 0 + 11#64) .full hd_prefix ∗
        ptsToUninit (dst + 10#64) (10 - hd_prefix.length) ∗ ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp))
    (by rw [sepWorld_interp, sepWorld_interp, hdst_split]; sep_perm) ?_
  wp_erased_store; rw [bv16_trunc64_zext16]; wp_erased_pure
  -- Pair 1: `r1 / 1000000` → `dst + 2`
  refine Entails.trans (Q := Shallow.interpWorld sepWorld ⟨digitsTblMem tblAddr,
      ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
      ptsToUninit (dst + 2#64) 2 ∗ ptsToUninit (dst + 4#64) 2 ∗
      ptsToUninit (dst + 6#64) 2 ∗ ptsToUninit (dst + 8#64) 2 ∗
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsTo (ab 0 + 11#64) .full hd_prefix ∗
      ptsToUninit (dst + 10#64) (10 - hd_prefix.length) ∗ ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp)
    (by rw [sepWorld_interp, sepWorld_interp]; sep_perm) ?_
  refine wpOps_load_digits_world (tblAddr := tblAddr) htbl hd1
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64, arm64V4Arch_symAddr_eq, hsym1,
          bvIns_abcc, bvIns_100m, bvIns_div1m_v1, h100m_zext, hdiv1m_zext,
          mulhU64_ofNat_div100m hm, h100m_sub, bv_div1m_v1_64 hr1_lt,
          bv32_trunc64_zext32, BitVec.zero_or,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_shl1_ofNat hd1]) ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit (dst + 2#64) 2 ∗ _)
    (by rw [sepWorld_interp]; sep_perm) ?_
  wp_erased_store; rw [bv16_trunc64_zext16]; wp_erased_pure
  -- Pair 2: `r2 / 10000` → `dst + 4`
  refine Entails.trans (Q := Shallow.interpWorld sepWorld ⟨digitsTblMem tblAddr,
      ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
      ptsTo (dst + 2#64) .full (AsmCore.leBytes16 (twoDigitU16 (r1 / 1000000))) ∗
      ptsToUninit (dst + 4#64) 2 ∗ ptsToUninit (dst + 6#64) 2 ∗ ptsToUninit (dst + 8#64) 2 ∗
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsTo (ab 0 + 11#64) .full hd_prefix ∗
      ptsToUninit (dst + 10#64) (10 - hd_prefix.length) ∗ ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp)
    (by rw [sepWorld_interp]; sep_perm) ?_
  refine wpOps_load_digits_world (tblAddr := tblAddr) htbl hd2
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64, arm64V4Arch_symAddr_eq, hsym1,
          bvIns_abcc, bvIns_100m, bvIns_div1m_v1, bvIns_1m, bvIns_div10k_v1,
          h100m_zext, hdiv1m_zext, hdiv10k_zext, bv32_trunc64_zext32, BitVec.zero_or,
          mulhU64_ofNat_div100m hm, h100m_sub, bv_div1m_v1_64 hr1_lt, bv32_msub_1000000,
          bv_div10k_v1_64 hr2_lt, bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv64_shl1_ofNat hd2, r2]) ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit (dst + 4#64) 2 ∗ _)
    (by rw [sepWorld_interp]; sep_perm) ?_
  wp_erased_store; rw [bv16_trunc64_zext16]; wp_erased_pure
  -- Pair 3: `r3 / 100` → `dst + 6`
  refine Entails.trans (Q := Shallow.interpWorld sepWorld ⟨digitsTblMem tblAddr,
      ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
      ptsTo (dst + 2#64) .full (AsmCore.leBytes16 (twoDigitU16 (r1 / 1000000))) ∗
      ptsTo (dst + 4#64) .full (AsmCore.leBytes16 (twoDigitU16 (r2 / 10000))) ∗
      ptsToUninit (dst + 6#64) 2 ∗ ptsToUninit (dst + 8#64) 2 ∗
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsTo (ab 0 + 11#64) .full hd_prefix ∗
      ptsToUninit (dst + 10#64) (10 - hd_prefix.length) ∗ ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp)
    (by rw [sepWorld_interp]; sep_perm) ?_
  refine wpOps_load_digits_world (tblAddr := tblAddr) htbl hd3
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64, arm64V4Arch_symAddr_eq, hsym1,
          bvIns_abcc, bvIns_100m, bvIns_div1m_v1, bvIns_1m, bvIns_div10k_v1,
          h100m_zext, hdiv1m_zext, hdiv10k_zext, bv32_trunc64_zext32, BitVec.zero_or,
          mulhU64_ofNat_div100m hm, h100m_sub, bv_div1m_v1_64 hr1_lt, bv32_msub_1000000,
          bv_div10k_v1_64 hr2_lt, bv32_msub_10000, bv_div100_ubfx hr3_lt,
          bv32_trunc64_ofNat, bv64_zext32_ofNat,
          bv64_shl1_ofNat hd3, r2, r3]) ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit (dst + 6#64) 2 ∗ _)
    (by rw [sepWorld_interp]; sep_perm) ?_
  wp_erased_store; rw [bv16_trunc64_zext16]; wp_erased_pure
  -- Pair 4: `r3 % 100` → `dst + 8`
  refine Entails.trans (Q := Shallow.interpWorld sepWorld ⟨digitsTblMem tblAddr,
      ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
      ptsTo (dst + 2#64) .full (AsmCore.leBytes16 (twoDigitU16 (r1 / 1000000))) ∗
      ptsTo (dst + 4#64) .full (AsmCore.leBytes16 (twoDigitU16 (r2 / 10000))) ∗
      ptsTo (dst + 6#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 / 100))) ∗
      ptsToUninit (dst + 8#64) 2 ∗
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsTo (ab 0 + 11#64) .full hd_prefix ∗
      ptsToUninit (dst + 10#64) (10 - hd_prefix.length) ∗ ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp)
    (by rw [sepWorld_interp]; sep_perm) ?_
  refine wpOps_load_digits_world (tblAddr := tblAddr) htbl hd4
    (by simp (discharger := omega) only [envGet, List.getD_cons_zero, Val.as64, arm64V4Arch_symAddr_eq, hsym1,
          bvIns_abcc, bvIns_100m, bvIns_div1m_v1, bvIns_1m, bvIns_div10k_v1,
          h100m_zext, hdiv1m_zext, hdiv10k_zext, bv32_trunc64_zext32, BitVec.zero_or,
          mulhU64_ofNat_div100m hm, h100m_sub, bv_div1m_v1_64 hr1_lt, bv32_msub_1000000,
          bv_div10k_v1_64 hr2_lt, bv32_msub_10000, bv_div100_ubfx hr3_lt, bv32_msub_100,
          bv32_trunc64_ofNat, bv64_zext32_ofNat, bv64_and_ffff_ofNat,
          bv64_shl1_ofNat hd4, r2, r3]) ?_
  wp_erased_pure
  refine Entails.trans (Q := ptsToUninit (dst + 8#64) 2 ∗ _)
    (by rw [sepWorld_interp]; sep_perm) ?_
  wp_erased_store; rw [bv16_trunc64_zext16]; wp_erased_steps
  -- Join the 5 written u16 pairs into `tenDigitBytes m`, merge with `hd_prefix`, and enter block 6
  have htot_len : (decimalBytesNat val.toNat).length = hd_prefix.length + 10 := by
    rw [hdec, List.length_append, tenDigitBytes_length]
  have hdst10 : dst + 10#64 = ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length := by
    rw [hdst, htot_len]; bv_omega
  rw [hdst10]
  have hjoin10 :
      (ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
       ptsTo (dst + 2#64) .full (AsmCore.leBytes16 (twoDigitU16 (r1 / 1000000))) ∗
       ptsTo (dst + 4#64) .full (AsmCore.leBytes16 (twoDigitU16 (r2 / 10000))) ∗
       ptsTo (dst + 6#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 / 100))) ∗
       ptsTo (dst + 8#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 % 100)))) =
      ptsTo dst .full (tenDigitBytes m) := by
    unfold tenDigitBytes; simp only [List.append_assoc]
    rw [← join_u16_ptsTo hd0 (by simp [twoDigitBytes]),
        ← join_u16_ptsTo (a := dst + 2#64) hd1 (by simp [twoDigitBytes]),
        show dst + 2#64 + 2#64 = dst + 4#64 by bv_omega,
        ← join_u16_ptsTo (a := dst + 4#64) hd2 (by simp [twoDigitBytes]),
        show dst + 4#64 + 2#64 = dst + 6#64 by bv_omega,
        ← join_u16_ptsTo (a := dst + 6#64) hd3 (by simp [twoDigitBytes]),
        show dst + 6#64 + 2#64 = dst + 8#64 by bv_omega,
        leBytes16_twoDigitU16 _ hd4]
  have hjoin_all :
      (ptsTo (ab 0 + 11#64) .full hd_prefix ∗ ptsTo dst .full (tenDigitBytes m)) =
      ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) := by
    rw [hdec, hdst]; exact (ptsTo_append (by rw [tenDigitBytes_length]; omega)).symm
  refine Entails.trans (Q :=
      ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
      (ptsTo (ab 0 + 11#64) .full hd_prefix ∗
       (ptsTo dst .full (AsmCore.leBytes16 (twoDigitU16 (m / 100000000))) ∗
        ptsTo (dst + 2#64) .full (AsmCore.leBytes16 (twoDigitU16 (r1 / 1000000))) ∗
        ptsTo (dst + 4#64) .full (AsmCore.leBytes16 (twoDigitU16 (r2 / 10000))) ∗
        ptsTo (dst + 6#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 / 100))) ∗
        ptsTo (dst + 8#64) .full (AsmCore.leBytes16 (twoDigitU16 (r3 % 100))))) ∗
      ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length) (10 - hd_prefix.length) ∗
      ptsToUninit (ab 0 + 31#64) 1)
    (by refine Entails.trans (Q := _ ∗ Shallow.interp (digitsTblMem tblAddr)) ?_ (sepConj_elim_left _ _)
        sep_perm) ?_
  rw [hjoin10, hjoin_all, show 10 - hd_prefix.length = 20 - (decimalBytesNat val.toNat).length by omega]
  exact toStringSize_v4_tail hcall_mc hab hsret

public section

/-- Complete ProofLib V4 `Shallow` body WP theorem for `toStringSize_l1`
    (`std::__1::to_string(unsigned long)`). Arguments match `toStringSize_cc`:
    `[val, sretPtr]`. -/
theorem toStringSize_wpFnTerm
    {onExit : ProcessOutcome → Prop} {envCtx : Arm64EnvCtx}
    {ab : AllocaId → BitVec 64} {tblAddr val sretPtr : BitVec 64}
    (hsym1 : envCtx.symAddr 1 = tblAddr)
    (htbl : tblAddr.toNat + 200 ≤ 2 ^ 64)
    (hsret : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hab : (ab 0).toNat + 32 ≤ 2 ^ 64)
    (hcall_b10 : ∀ u : BitVec 32, envCtx.calls 0 1 (toStringBase10V4Spec u))
    (hcall_mc : envCtx.calls 2 2 (toStringMemcpyV4Spec (decimalBytesNat val.toNat))) :
    (ptsTo tblAddr .discarded std_1_itoa_digits_base_10Atom.bytes ∗
     ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 32) ⊢
      wpFnTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } toStringSize_l1 ab
        (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun rets => |==> (allocaRes toStringSize_l1.allocas ab ∗
          matchGprList 0 rets (fun _ => LibcxxStringSsoAt sretPtr (decimalBytesNat val.toNat))))
        (fun out _ => onExit out) [.int .w64 val, .int .w64 sretPtr] := by
  have h32 : ptsToUninit (ab 0) 32 =
      (ptsToUninit (ab 0) 11 ∗ ptsToUninit (ab 0 + 11#64) 10 ∗
       ptsToUninit (ab 0 + 21#64) 10 ∗ ptsToUninit (ab 0 + 31#64) 1) := by
    have s1 := ptsToUninit_add (addr := ab 0) (m := 11) (n := 21) (by omega)
    have s2 := ptsToUninit_add (addr := ab 0 + 11#64) (m := 10) (n := 11) (by omega)
    have s3 := ptsToUninit_add (addr := ab 0 + 21#64) (m := 10) (n := 1) (by omega)
    rw [show ab 0 + 11#64 + 10#64 = ab 0 + 21#64 by bv_omega] at s2
    rw [show ab 0 + 21#64 + 10#64 = ab 0 + 31#64 by bv_omega] at s3
    change ptsToUninit (ab 0) (11 + 21) = _
    rw [s1, show (21 : Nat) = 10 + 11 by omega, s2, show (11 : Nat) = 10 + 1 by omega, s3]
  refine Entails.trans (Q := Shallow.interpWorld sepWorld
      ⟨digitsTblMem tblAddr,
       ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsToUninit (ab 0 + 11#64) 10 ∗
       ptsToUninit (ab 0 + 21#64) 10 ∗ ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp)
    (by rw [sepWorld_interp]
        simp only [digitsTblMem, shallow_interp_cons_some, shallow_interpFrom_nil, sepConj_emp]
        rw [← h32]; sep_perm) ?_
  wp_erased_enter; wp_erased_steps
  by_cases hlt32 : val.toNat < 2 ^ 32
  · -- Branch 1: `val < 2^32` → call `__base_10_u32(ab 0 + 11, val)`
    have hsh : val >>> 32 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]; omega
    rw [hsh]; simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    apply wpBlockTerm_enter rfl
    dsimp only [List.reverse, List.reverseAux]
    wp_erased_pure
    have htr_toNat : (val.truncate 32).toNat = val.toNat := by
      rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt hlt32
    have htr_zext : (val.truncate 32).zeroExtend 64 = val := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, htr_toNat, Nat.mod_eq_of_lt val.isLt]
    refine Entails.trans (Q := (toStringBase10V4Spec (val.truncate 32)).pre
        [.int .w64 (ab 0 + 11#64), .int .w64 val] ∗
        (Shallow.interp (digitsTblMem tblAddr) ∗
          ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
          ptsToUninit (ab 0 + 21#64) 10 ∗ ptsToUninit (ab 0 + 31#64) 1))
      (by simp only [toStringBase10V4Spec, mkV4GprSpec, matchGprList, sepWorld_interp, sepConj_emp]
          exact Entails.trans (pure_sepConj_intro_left
            (φ := True ∧ (ab 0 + 11#64).toNat + 10 ≤ 2 ^ 64)
            ⟨trivial, by bv_omega⟩ (Entails.refl _)) (by sep_perm)) ?_
    refine wpOps_cons_call_eq (by simp [envGetList, envGet, BitVec.zero_or, htr_zext])
      (hcall_b10 (val.truncate 32)) fun rets => ?_
    simp only [toStringBase10V4Spec, mkV4GprSpec, matchGprList]
    rw [sepConj_comm]
    refine matchGprList_sep_elim1 (Q := fun rs =>
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _ (rs.reverse ++ _) _)
        fun ret => ?_
    dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
    rw [htr_toNat]
    refine Entails.trans (Q := ⌜ret = ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length⌝ ∗ _)
      (by sep_perm) (pure_sepConj_elim_left fun hret => ?_)
    subst hret
    wp_erased_steps
    simp only [BitVec.zero_or]
    have hlen_le10 : (decimalBytesNat val.toNat).length ≤ 10 :=
      decimalBytesNat_u32_length_le val.toNat hlt32
    have hmerge :
        (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length) ∗
         ptsToUninit (ab 0 + 21#64) 10) =
        ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
          (20 - (decimalBytesNat val.toNat).length) := by
      have s := ptsToUninit_add
        (addr := ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
        (m := 10 - (decimalBytesNat val.toNat).length) (n := 10) (by omega)
      rw [show ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length +
          BitVec.ofNat 64 (10 - (decimalBytesNat val.toNat).length) = ab 0 + 21#64 by bv_omega] at s
      rw [show 20 - (decimalBytesNat val.toNat).length =
          (10 - (decimalBytesNat val.toNat).length) + 10 by omega, s]
    refine Entails.trans (Q :=
        ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
        ptsTo (ab 0 + 11#64) .full (decimalBytesNat val.toNat) ∗
        (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 (decimalBytesNat val.toNat).length)
            (10 - (decimalBytesNat val.toNat).length) ∗
          ptsToUninit (ab 0 + 21#64) 10) ∗
        ptsToUninit (ab 0 + 31#64) 1)
      (by refine Entails.trans (Q := _ ∗ Shallow.interp (digitsTblMem tblAddr)) (by sep_perm)
            (sepConj_elim_left _ _)) ?_
    rw [hmerge]
    exact toStringSize_v4_tail hcall_mc hab hsret
  · -- Branch 2/3: `2^32 ≤ val.toNat`
    have hsh_ne : ((val >>> 32) != 0#64) = true := bne_iff_ne.mpr fun h => by
      have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat] at this; omega
    rw [hsh_ne]; simp only [↓reduceIte]
    apply wpBlockTerm_enter rfl
    dsimp only [List.reverse, List.reverseAux]
    wp_erased_steps
    by_cases hle10 : val.toNat ≤ 9999999999
    · -- Branch 2: `2^32 ≤ val ≤ 9999999999` (10 digits directly via block 5)
      have hcond : (!((9999999999#64).ule val && !val - 9999999999#64 == 0#64)) = true := by
        by_cases heq : val = 9999999999#64
        · subst heq; decide
        · have hne : (9999999999#64).ule val = false := by
            simp only [BitVec.ule, BitVec.toNat_ofNat]
            have hlt : val.toNat < 9999999999 := by
              have : val.toNat ≠ 9999999999 := fun h => heq (by apply BitVec.eq_of_toNat_eq; simpa using h)
              omega
            exact decide_eq_false (by omega)
          simp [hne]
      rw [BitVec.zero_or, bvIns_9999999999, hcond]; simp only [↓reduceIte]
      apply wpBlockTerm_enter rfl
      dsimp only [List.reverse, List.reverseAux]
      wp_erased_steps
      simp only [BitVec.zero_or]
      have hval_ofNat : val = BitVec.ofNat 64 val.toNat := by apply BitVec.eq_of_toNat_eq; simp
      rw [show ([.int .w64 (ab 0 + 11#64), .int .w64 sretPtr, .int .w64 val] : List Val) =
          [.int .w64 (ab 0 + 11#64), .int .w64 sretPtr, .int .w64 (BitVec.ofNat 64 val.toNat)] by
        rw [← hval_ofNat]]
      refine Entails.trans (Q := Shallow.interpWorld sepWorld
          ⟨digitsTblMem tblAddr,
           ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗ ptsTo (ab 0 + 11#64) .full [] ∗
           ptsToUninit (ab 0 + 11#64) 10 ∗
           ptsToUninit (ab 0 + 11#64 + 10#64) (10 - ([] : List (BitVec 8)).length) ∗
           ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp)
        (by rw [sepWorld_interp, sepWorld_interp, ptsTo_nil,
                show ab 0 + 11#64 + 10#64 = ab 0 + 21#64 by bv_omega, emp_sepConj]; sep_perm) ?_
      exact toStringSize_v4_b5 (m := val.toNat) (hd_prefix := []) hsym1 htbl hcall_mc hab hsret
        (by omega) (by simp) (by decide) (by simpa using decimalBytesNat_10 (by omega) (by omega))
    · -- Branch 3: `10000000000 ≤ val < 2^64` (high digits via `__base_10_u32` + low 10 digits via block 5)
      have hcond : (!((9999999999#64).ule val && !val - 9999999999#64 == 0#64)) = false := by
        have h1 : (9999999999#64).ule val = true := by
          simp only [BitVec.ule, BitVec.toNat_ofNat]; exact decide_eq_true (by omega)
        have h2 : (val - 9999999999#64 == 0#64) = false := beq_false_of_ne (by bv_omega)
        simp [h1, h2]
      rw [BitVec.zero_or, bvIns_9999999999, hcond]; simp only [Bool.false_eq_true, ↓reduceIte]
      apply wpBlockTerm_enter rfl
      dsimp only [List.reverse, List.reverseAux]
      wp_erased_pure
      have hq_lt : val.toNat / 10000000000 < 2 ^ 32 := by have := val.isLt; omega
      let q32 : BitVec 32 := BitVec.ofNat 32 (val.toNat / 10000000000)
      have hq32_toNat : q32.toNat = val.toNat / 10000000000 := by
        dsimp only [q32]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq_lt]
      have h128_dbe6 : BitVec.zeroExtend 128 0xdbe6fecebdedd5bf#64 = 0xdbe6fecebdedd5bf#128 := rfl
      have hq_div := bv_umulh_div10e10 val
      let qlen := (decimalBytesNat (val.toNat / 10000000000)).length
      refine Entails.trans (Q := (toStringBase10V4Spec q32).pre
          [.int .w64 (ab 0 + 11#64), .int .w64 (BitVec.ofNat 64 (val.toNat / 10000000000))] ∗
          (Shallow.interp (digitsTblMem tblAddr) ∗
            ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
            ptsToUninit (ab 0 + 21#64) 10 ∗ ptsToUninit (ab 0 + 31#64) 1))
        (by simp only [toStringBase10V4Spec, mkV4GprSpec, matchGprList, bv32_trunc64_ofNat hq_lt,
              sepWorld_interp, sepConj_emp]
            exact Entails.trans (pure_sepConj_intro_left
              (φ := BitVec.ofNat 32 (val.toNat / 10000000000) = q32 ∧ (ab 0 + 11#64).toNat + 10 ≤ 2 ^ 64)
              ⟨rfl, by bv_omega⟩ (Entails.refl _)) (by sep_perm)) ?_
      refine wpOps_cons_call_eq
        (by simp only [envGetList, envGet, List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ,
              evalBinOp_mulhU_64, bvIns_dbe6, h128_dbe6, hq_div, bv32_trunc64_ofNat hq_lt, bv64_zext32_ofNat hq_lt,
              BitVec.zero_or])
        (hcall_b10 q32) fun rets => ?_
      simp only [toStringBase10V4Spec, mkV4GprSpec, matchGprList]
      rw [sepConj_comm]
      refine matchGprList_sep_elim1 (Q := fun rs =>
          wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab (fun out _ => onExit out) _ (rs.reverse ++ _) _)
          fun ret => ?_
      dsimp only [List.reverse, List.reverseAux, List.cons_append, List.nil_append]
      rw [hq32_toNat]
      refine Entails.trans (Q := ⌜ret = ab 0 + 11#64 + BitVec.ofNat 64 qlen⌝ ∗ _)
        (by sep_perm) (pure_sepConj_elim_left fun hret => ?_)
      subst hret
      wp_erased_steps
      have hqlen_le : qlen ≤ 10 := decimalBytesNat_u32_length_le _ hq_lt
      simp only [BitVec.zero_or, bvIns_dbe6, mulhU64_ofNat_div10e10 val, bv_madd_sub_10e10 val]
      have hrepart :
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) (10 - qlen) ∗
           ptsToUninit (ab 0 + 21#64) 10) =
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) 10 ∗
           ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen + 10#64) (10 - qlen)) := by
        have sL := ptsToUninit_add (addr := ab 0 + 11#64 + BitVec.ofNat 64 qlen) (m := 10 - qlen) (n := 10) (by omega)
        have sR := ptsToUninit_add (addr := ab 0 + 11#64 + BitVec.ofNat 64 qlen) (m := 10) (n := 10 - qlen) (by omega)
        rw [show ab 0 + 11#64 + BitVec.ofNat 64 qlen + BitVec.ofNat 64 (10 - qlen) = ab 0 + 21#64 by bv_omega] at sL
        rw [← sL, ← sR, show 10 - qlen + 10 = 10 + (10 - qlen) by omega]
      have hrepart3 :
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) (10 - qlen) ∗
           ptsToUninit (ab 0 + 21#64) 10 ∗ ptsToUninit (ab 0 + 31#64) 1) =
          (ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) 10 ∗
           ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen + 10#64) (10 - qlen) ∗
           ptsToUninit (ab 0 + 31#64) 1) := by
        rw [← sepConj_assoc, hrepart, sepConj_assoc]
      refine Entails.trans (Q := Shallow.interpWorld sepWorld
          ⟨digitsTblMem tblAddr,
           ptsToUninit sretPtr 24 ∗ ptsToUninit (ab 0) 11 ∗
           ptsTo (ab 0 + 11#64) .full (decimalBytesNat (val.toNat / 10000000000)) ∗
           ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen) 10 ∗
           ptsToUninit (ab 0 + 11#64 + BitVec.ofNat 64 qlen + 10#64) (10 - qlen) ∗
           ptsToUninit (ab 0 + 31#64) 1⟩ ∗ emp)
        (by rw [sepWorld_interp, sepConj_emp, ← hrepart3]; sep_perm) ?_
      exact toStringSize_v4_b5 (m := val.toNat % 10000000000)
        (hd_prefix := decimalBytesNat (val.toNat / 10000000000))
        hsym1 htbl hcall_mc hab hsret (by omega) rfl hqlen_le (decimalBytesNat_div10e10 (by omega))

end -- public section

end VerifiedLibraries.Libcxx
