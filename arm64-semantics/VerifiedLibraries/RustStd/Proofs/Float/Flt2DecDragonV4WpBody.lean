/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpStages

/-!
# V4 `dragon::format_shortest` Loop-Body Helpers (`Blk99..105`, `Blk113..130`, `Blk48`)
(`VerifiedLibraries.RustStd.Proofs.Float.Flt2DecDragonV4WpBody`)

Internal proof module (privately imported by `Flt2DecDragonDigitLoop` and `Flt2DecDragonScale`):
- Reusable 168-byte `.w128` copy helpers (`wp_load_big_w128`, `dragon_split_uninit168_11`,
  `dragon_join_big_11`) used by `Blk99`, `Blk11`, and `Blk46`.
- Pure `Ordering` comparison lemmas for `Blk22/23`, `Blk97/98/111`, and `Blk110/112/131`.
- `dragon_blk99_to_106_ok` (`Blk99..Blk105 -> Blk106`): copy `sv` to `upper` and add `smh`.
- `dragon_blk113_to_49_ok` (`Blk113..Blk130 + Blk48 -> Blk49`): multiply `sv, sml, smh` by 10.
-/

set_option autoImplicit false
set_option exponentiation.threshold 2048

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4 FloatV4

/-! ## 1. Reusable 168-Byte `.w128` Copy & Pure Ordering Helpers -/

theorem encodeLE_w128_decodeLE (bs : List (BitVec 8)) (hlen : bs.length = 16) :
    Val.encodeLE .w128 (Val.decodeLE .w128 bs) = bs := by
  simp only [Val.decodeLE, Val.encodeLE, Val.as128]
  rw [AtomSep.Pure.leBytes128_word128OfBytesLE (off := 0) (by omega)]
  simp [List.take_of_length_le (by omega : bs.length ≤ 16)]

/-- Read a 16-byte `.w128` chunk at `off` from `ptsTo base .full bs` (`bs.length = 168`) without splitting. -/
theorem wp_load_big_w128 {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {R : SepProp}
    (hbs : bs.length = 168) (hoff : off + 16 ≤ 168)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hRest : (ptsTo base .full bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit rest
        (Val.decodeLE .w128 (AtomSep.Pure.readSlice bs off 16) :: env) k) :
    (ptsTo base .full bs ∗ R) ⊢
      wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.load .w128 addrVar :: rest) env k :=
  wpOps_cons_load_ro_erased envCtx cfg ab onExit .w128 addrVar rest env k R base .full
    bs off (AtomSep.Pure.readSlice bs off 16) hAddr (by rw [hbs]; simp [MemW.bytes]; omega) rfl hRest

/-- Split `ptsToUninit dst 168` into ten 16-byte chunks (`0, 16, ..., 144`) plus one 8-byte chunk (`160`). -/
theorem dragon_split_uninit168_11 (dst : BitVec 64) (hbnd : dst.toNat + 168 ≤ 2 ^ 64) :
    ptsToUninit dst 168 ⊢
      ptsToUninit dst 16 ∗ ptsToUninit (dst + 16#64) 16 ∗
      ptsToUninit (dst + 32#64) 16 ∗ ptsToUninit (dst + 48#64) 16 ∗
      ptsToUninit (dst + 64#64) 16 ∗ ptsToUninit (dst + 80#64) 16 ∗
      ptsToUninit (dst + 96#64) 16 ∗ ptsToUninit (dst + 112#64) 16 ∗
      ptsToUninit (dst + 128#64) 16 ∗ ptsToUninit (dst + 144#64) 16 ∗
      ptsToUninit (dst + 160#64) 8 := by
  have h6 := dragon_split_uninit168_6 dst hbnd
  have ha1 : dst + 32#64 + 16#64 = dst + 48#64 := by bv_omega
  have ha2 : dst + 64#64 + 16#64 = dst + 80#64 := by bv_omega
  have ha3 : dst + 96#64 + 16#64 = dst + 112#64 := by bv_omega
  have ha4 : dst + 128#64 + 16#64 = dst + 144#64 := by bv_omega
  have s0 := dragon_split_uninit32_2 dst
  have s1 := dragon_split_uninit32_2 (dst + 32#64)
  have s2 := dragon_split_uninit32_2 (dst + 64#64)
  have s3 := dragon_split_uninit32_2 (dst + 96#64)
  have s4 := dragon_split_uninit32_2 (dst + 128#64)
  rw [ha1] at s1; rw [ha2] at s2; rw [ha3] at s3; rw [ha4] at s4
  exact Entails.trans h6
    (Entails.trans (sepConj_mono s0 (sepConj_mono s1 (sepConj_mono s2 (sepConj_mono s3 (sepConj_mono s4 Entails.rfl)))))
      (by sep_perm))

private theorem readSlice_append_adj (bs : List (BitVec 8)) (off m n : Nat)
    (h : off + m + n ≤ bs.length) :
    AtomSep.Pure.readSlice bs off m ++ AtomSep.Pure.readSlice bs (off + m) n =
      AtomSep.Pure.readSlice bs off (m + n) := by
  unfold AtomSep.Pure.readSlice
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro j hj1 hj2
    simp only [List.length_append, List.length_take, List.length_drop] at hj1
    by_cases hlt : j < m
    · rw [List.getElem_append_left (by simp [List.length_take, List.length_drop]; omega),
          List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
    · rw [List.getElem_append_right (by simp [List.length_take, List.length_drop]; omega),
          List.getElem_take, List.getElem_drop, List.getElem_take, List.getElem_drop]
      simp only [List.length_take, List.length_drop, Nat.min_eq_left (by omega : m ≤ bs.length - off)]
      congr 1; omega

/-- Rejoin ten 16-byte `readSlice` chunks plus the final 8-byte `sz` chunk into `ptsTo dst .full bs`. -/
theorem dragon_join_big_11 (dst : BitVec 64) (bs : List (BitVec 8))
    (_hbnd : dst.toNat + 168 ≤ 2 ^ 64) (hbs : bs.length = 168) :
    (ptsTo dst .full (AtomSep.Pure.readSlice bs 0 16) ∗
     ptsTo (dst + 16#64) .full (AtomSep.Pure.readSlice bs 16 16) ∗
     ptsTo (dst + 32#64) .full (AtomSep.Pure.readSlice bs 32 16) ∗
     ptsTo (dst + 48#64) .full (AtomSep.Pure.readSlice bs 48 16) ∗
     ptsTo (dst + 64#64) .full (AtomSep.Pure.readSlice bs 64 16) ∗
     ptsTo (dst + 80#64) .full (AtomSep.Pure.readSlice bs 80 16) ∗
     ptsTo (dst + 96#64) .full (AtomSep.Pure.readSlice bs 96 16) ∗
     ptsTo (dst + 112#64) .full (AtomSep.Pure.readSlice bs 112 16) ∗
     ptsTo (dst + 128#64) .full (AtomSep.Pure.readSlice bs 128 16) ∗
     ptsTo (dst + 144#64) .full (AtomSep.Pure.readSlice bs 144 16) ∗
     ptsTo (dst + 160#64) .full (AtomSep.Pure.readSlice bs 160 8)) ⊢
      ptsTo dst .full bs := by
  have step : ∀ (m n : Nat) (h : m + n ≤ 168),
      ptsTo dst .full (AtomSep.Pure.readSlice bs 0 m) ∗
      ptsTo (dst + BitVec.ofNat 64 m) .full (AtomSep.Pure.readSlice bs m n) ⊢
        ptsTo dst .full (AtomSep.Pure.readSlice bs 0 (m + n)) := by
    intro m n h
    have hl1 : (AtomSep.Pure.readSlice bs 0 m).length = m := by
      simp [AtomSep.Pure.readSlice, List.length_take, hbs]; omega
    have hl2 : (AtomSep.Pure.readSlice bs m n).length = n := by
      simp [AtomSep.Pure.readSlice, List.length_take, List.length_drop, hbs]; omega
    have happ := ptsTo_append (addr := dst) (dq := .full)
      (bs1 := AtomSep.Pure.readSlice bs 0 m) (bs2 := AtomSep.Pure.readSlice bs m n)
      (by rw [hl1, hl2]; omega)
    rw [hl1] at happ
    have hcat := readSlice_append_adj bs 0 m n (by omega)
    simp only [Nat.zero_add] at hcat
    rw [hcat] at happ
    exact Entails.of_eq happ.symm
  have h1 := step 16 16 (by omega)
  have h2 := step 32 16 (by omega)
  have h3 := step 48 16 (by omega)
  have h4 := step 64 16 (by omega)
  have h5 := step 80 16 (by omega)
  have h6 := step 96 16 (by omega)
  have h7 := step 112 16 (by omega)
  have h8 := step 128 16 (by omega)
  have h9 := step 144 16 (by omega)
  have h10 := step 160 8 (by omega)
  have hfull : AtomSep.Pure.readSlice bs 0 168 = bs := by
    simp [AtomSep.Pure.readSlice, List.take_of_length_le (by omega : bs.length ≤ 168)]
  rw [hfull] at h10
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h1 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h2 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h3 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h4 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h5 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h6 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h7 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h8 Entails.rfl) ?_)
  refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono h9 Entails.rfl) ?_)
  exact Entails.trans (by sep_perm) h10

theorem readSlice_length_16 (bs : List (BitVec 8)) (off : Nat) (hbs : bs.length = 168)
    (hoff : off + 16 ≤ 168) : (AtomSep.Pure.readSlice bs off 16).length = 16 := by
  simp [AtomSep.Pure.readSlice, List.length_take, List.length_drop, hbs]; omega

theorem dragon_ord_cond_sgt (inclusive : Bool) (a b : Nat) (ordBv : BitVec 64)
    (hord : (a < b → ordBv = 0xffffffff#64) ∧ (a = b → ordBv = 0#64) ∧ (b < a → ordBv = 1#64)) :
    ((ordBv.truncate 8).signExtend 32).slt (BitVec.ofNat 32 (if inclusive then 1 else 0)) =
      (if inclusive then decide (a ≤ b) else decide (a < b)) := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · rw [hord.1 hlt]
    have hle : a ≤ b := by omega
    cases inclusive <;> simp [hlt, hle]; all_goals decide
  · rw [hord.2.1 heq]
    have hle : a ≤ b := by omega
    have hnl : ¬ (a < b) := by omega
    cases inclusive <;> simp [hle, hnl]; all_goals decide
  · rw [hord.2.2 hgt]
    have hnl : ¬ (a < b) := by omega
    have hnle : ¬ (a ≤ b) := by omega
    cases inclusive <;> simp [hnl, hnle]; all_goals decide

theorem dragon_ord_cond_sle (inclusive : Bool) (a b : Nat) (ordBv : BitVec 64)
    (hord : (a < b → ordBv = 0xffffffff#64) ∧ (a = b → ordBv = 0#64) ∧ (b < a → ordBv = 1#64)) :
    (BitVec.ofNat 32 (if inclusive then 1 else 0)).sle ((ordBv.truncate 8).signExtend 32) =
      !(if inclusive then decide (a ≤ b) else decide (a < b)) := by
  rcases Nat.lt_trichotomy a b with hlt | heq | hgt
  · rw [hord.1 hlt]
    have hle : a ≤ b := by omega
    cases inclusive <;> simp [hlt, hle]; all_goals decide
  · rw [hord.2.1 heq]
    have hle : a ≤ b := by omega
    have hnl : ¬ (a < b) := by omega
    cases inclusive <;> simp [hle, hnl]; all_goals decide
  · rw [hord.2.2 hgt]
    have hnl : ¬ (a < b) := by omega
    have hnle : ¬ (a ≤ b) := by omega
    cases inclusive <;> simp [hnl, hnle]; all_goals decide

theorem dragon_add_inv_step {a b c d x y z w p : Nat}
    (hinv : a + x * p = b + c)
    (hstep : d + w * 2 ^ 32 = y + z + x) :
    (a + p * d) + w * (p * 2 ^ 32) = (b + p * (y + 0)) + (c + p * (z + 0)) := by
  have hm : p * (d + w * 2 ^ 32) = p * (y + z + x) := congrArg (p * ·) hstep
  simp only [Nat.mul_add, Nat.add_zero] at hm ⊢
  rw [show x * p = p * x from Nat.mul_comm _ _] at hinv
  rw [show w * (p * 2 ^ 32) = p * (w * 2 ^ 32) by rw [← Nat.mul_assoc, Nat.mul_comm w p, Nat.mul_assoc]]
  omega

theorem dragon_mul10_inv_step {a b d x y z p : Nat}
    (hinv : a + x * p = b * 10)
    (hstep : d + y * 2 ^ 32 = z * 10 + x) :
    (a + p * d) + y * (p * 2 ^ 32) = (b + p * (z + 0)) * 10 := by
  have hm : p * (d + y * 2 ^ 32) = p * (z * 10 + x) := congrArg (p * ·) hstep
  simp only [Nat.mul_add, Nat.add_mul, Nat.add_zero] at hm ⊢
  rw [show x * p = p * x from Nat.mul_comm _ _] at hinv
  rw [show y * (p * 2 ^ 32) = p * (y * 2 ^ 32) by rw [← Nat.mul_assoc, Nat.mul_comm y p, Nat.mul_assoc]]
  rw [show p * (z * 10) = p * z * 10 by rw [Nat.mul_assoc]] at hm
  omega

theorem dragon_mul10_step_eq (limb : BitVec 32) (carry : BitVec 64) (hc : carry.toNat < 2 ^ 32) :
    let prod : BitVec 64 := carry + limb.zeroExtend 64 * 0xa#64
    (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat < 2 ^ 32 ∧
    (prod.truncate 32).toNat + (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ 32 =
      limb.toNat * 10 + carry.toNat := by
  have h := dragon_mul10_step_v4 limb carry hc
  dsimp only at h ⊢
  rw [show ((32#64 : BitVec 64).toNat % 64) = 32 from rfl]
  exact h

theorem dragon_mul10_step_comm (limb : BitVec 32) (carry : BitVec 64) (hc : carry.toNat < 2 ^ 32) :
    let prod : BitVec 64 := carry + 0xa#64 * limb.zeroExtend 64
    (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat < 2 ^ 32 ∧
    (prod.truncate 32).toNat + (prod >>> ((32#64 : BitVec 64).toNat % 64)).toNat * 2 ^ 32 =
      limb.toNat * 10 + carry.toNat := by
  have h := dragon_mul10_step_v4 limb carry hc
  have hcomm : (0xa#64 : BitVec 64) * limb.zeroExtend 64 = limb.zeroExtend 64 * 0xa#64 :=
    BitVec.mul_comm _ _
  dsimp only at h ⊢
  rw [hcomm, show ((32#64 : BitVec 64).toNat % 64) = 32 from rfl]
  exact h

private theorem bv64_ofNat_ne_one' {n : Nat} (h1 : 2 ≤ n) (h2 : n < 2 ^ 64) :
    BitVec.ofNat 64 n ≠ 1#64 := by
  intro h
  have ht : (BitVec.ofNat 64 n).toNat = 1 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at ht; omega

private theorem bv64_4_ne_4 {n : Nat} (h1 : 2 ≤ n) (h2 : 4 * n < 2 ^ 64) :
    BitVec.ofNat 64 (4 * n) ≠ 4#64 := by
  intro h
  have ht : (BitVec.ofNat 64 (4 * n)).toNat = 4 := by rw [h]; rfl
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2] at ht; omega

/-! ## 2. `Blk99..Blk105 -> Blk106`: Copy `sv` to `upper` and Compute `upper := sv + smh` -/

@[expose] def dragonBlk99Args (base bufPtr : BitVec 64) (inclusive : Bool)
    (bufLen sc cur svSz smlSz : Nat) (lowOrd : BitVec 64) : List Val :=
  [.int .w64 (base + 180#64), .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64), .int .w64 (BitVec.ofNat 64 smlSz),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (base + 1408#64), .int .w64 lowOrd]

@[expose] def dragonBlk106Args (base bufPtr : BitVec 64) (inclusive : Bool)
    (bufLen sc cur svSz smlSz smhSz upSz : Nat) (lowOrd : BitVec 64) : List Val :=
  [.int .w64 (base + 180#64), .int .w64 (BitVec.ofNat 64 upSz),
   .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64), .int .w64 (BitVec.ofNat 64 smlSz),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 smhSz),
   .int .w64 (base + 1408#64), .int .w64 lowOrd]

theorem wpOps_bupd_before_store {envCtx : Arm64EnvCtx} {cfg : Arm64CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {w : MemW} {addr val : VarId} {rest : List Op} {env : List Val} {k : List Val → SepProp}
    {P Q : SepProp}
    (hUpd : P ⊢ |==> Q)
    (hRest : Q ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addr val :: rest) env k) :
    P ⊢ wpOps arm64V4Arch .erased envCtx cfg ab onExit (Op.store w addr val :: rest) env k := by
  simp only [wpOps, wpOp, arm64V4Arch, arm64EmitLeak] at hRest ⊢
  have hAux : ∀ (A B X : SepProp), (A ⊢ |==> B) → (B ⊢ emp ∗ |==> X) → (A ⊢ emp ∗ |==> X) :=
    fun _ _ X h1 h2 =>
      Entails.trans (Entails.trans h1 (bupd_mono h2))
        (Entails.trans (bupd_mono (P := emp ∗ |==> X) (Q := |==> X) (by sep_perm))
          (Entails.trans (Entails.of_eq (bupd_trans X)) (by sep_perm)))
  exact hAux P Q _ hUpd hRest

theorem dragon_blk99_to_106_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sc cur sv svSz smlSz smh smhSz : Nat} {lowOrd : BitVec 64} {Pup Pframe : SepProp}
    (hbase_bnd : (ab 0).toNat + 1408 ≤ 2 ^ 64)
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hsmhSz_le : smhSz ≤ 40)
    (hup_lt : sv + smh < 2 ^ 1280)
    (hpup : Pup ⊢ |==> ptsToUninit (ab 0 + 1216#64) 168)
    (hCont : ∀ (upArr : List (BitVec 32)) (upSz : Nat) (_harr : upArr.length = 40),
      upSz ≤ 40 → bigVal upArr = sv + smh →
      (∀ j, upSz ≤ j → (hj : j < 40) → upArr[j]'(by omega) = 0#32) →
      (Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
       Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
       ptsTo (ab 0 + 1216#64) .full (bigBufBytes upArr (BitVec.ofNat 64 svSz)) ∗
       Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          106 (dragonBlk106Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz smhSz upSz lowOrd)) :
    (Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
     Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗
     Pup ∗
     Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        99 (dragonBlk99Args (ab 0) bufPtr inclusive bufLen sc cur svSz smlSz lowOrd) := by
  have hb_up : (ab 0 + 1216#64).toNat + 168 ≤ 2 ^ 64 := dragon_slot_bnd hbase_bnd (by omega)
  have hopen_raw : ∀ {ptr : BitVec 64} {v sz : Nat},
      Big32x40RawOwn ptr v sz ⊢
        ∃ₛ limbs : List (BitVec 32),
          ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = sz ∧ sz ≤ 40 ∧ bigVal limbs = v⌝ ∗
          ptsTo ptr .full (bigBufBytes (limbs ++ List.replicate (40 - sz) 0#32) (BitVec.ofNat 64 sz)) := by
    intro ptr v sz
    unfold Big32x40RawOwn
    refine sepExists_mono fun limbs => ?_
    apply pure_sepConj_elim_left; rintro ⟨hb, hl, hs, hv⟩
    rw [dragon_raw_open_eq hl hs]
    exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) ⟨hb, hl, hs, hv⟩) Entails.rfl)
  refine dragonWp_conseq (Q :=
      (∃ₛ lSv : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      ((∃ₛ lSmh : List (BitVec 32),
        ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ lSmh.length = smhSz ∧ smhSz ≤ 40 ∧ bigVal lSmh = smh⌝ ∗
        ptsTo (ab 0 + 352#64) .full (bigBufBytes (lSmh ++ List.replicate (40 - smhSz) 0#32) (BitVec.ofNat 64 smhSz))) ∗
       Pup ∗ Pframe))
    (sepConj_mono hopen_raw (sepConj_mono hopen_raw Entails.rfl)) ?_
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun lSv => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
      ((∃ₛ lSmh : List (BitVec 32),
        ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ lSmh.length = smhSz ∧ smhSz ≤ 40 ∧ bigVal lSmh = smh⌝ ∗
        ptsTo (ab 0 + 352#64) .full (bigBufBytes (lSmh ++ List.replicate (40 - smhSz) 0#32) (BitVec.ofNat 64 smhSz))) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       Pup ∗ Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sv, hlSv_len, _, hlSv_val⟩
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun lSmh => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ lSmh.length = smhSz ∧ smhSz ≤ 40 ∧ bigVal lSmh = smh⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes (lSmh ++ List.replicate (40 - smhSz) 0#32) (BitVec.ofNat 64 smhSz)) ∗
       Pup ∗ Pframe))
    (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_smh, hlSmh_len, _, hlSmh_val⟩
  let arrSv := lSv ++ List.replicate (40 - svSz) 0#32
  let arrSmh := lSmh ++ List.replicate (40 - smhSz) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlSv_len]; omega
  have harrSmh : arrSmh.length = 40 := by simp [arrSmh, hlSmh_len]; omega
  have hvalSv : bigVal arrSv = sv := by
    simp only [arrSv, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlSv_val]
  have hvalSmh : bigVal arrSmh = smh := by
    simp only [arrSmh, bigVal_append, bigVal_replicate_zero, Nat.mul_zero, Nat.add_zero, hlSmh_val]
  let bsSv := bigBufBytes arrSv (BitVec.ofNat 64 svSz)
  have hbsSv_len : bsSv.length = 168 := by
    unfold bsSv bigBufBytes; rw [List.length_append, u32ListBytes_length, harrSv]; simp [Arm64.leBytes64]
  have hclose_sv : ptsTo (ab 0 + 16#64) .full bsSv ⊢ Big32x40RawOwn (ab 0 + 16#64) sv svSz := by
    have h := dragon_rw_to_raw hb_sv harrSv hsvSz_le (fun j hj1 hj2 => getElem_bigArr_zero hlSv_len hj1 hj2)
    have ht := bigVal_take_eq_of_zero_hi harrSv hsvSz_le (Nat.le_refl 40)
      (fun j hj1 hj2 => getElem_bigArr_zero hlSv_len hj1 hj2)
    rw [List.take_of_length_le (by omega), hvalSv] at ht
    rwa [← ht] at h
  have hclose_smh : ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ⊢
      Big32x40RawOwn (ab 0 + 352#64) smh smhSz := by
    have h := dragon_rw_to_raw hb_smh harrSmh hsmhSz_le (fun j hj1 hj2 => getElem_bigArr_zero hlSmh_len hj1 hj2)
    have ht := bigVal_take_eq_of_zero_hi harrSmh hsmhSz_le (Nat.le_refl 40)
      (fun j hj1 hj2 => getElem_bigArr_zero hlSmh_len hj1 hj2)
    rw [List.take_of_length_le (by omega), hvalSmh] at ht
    rwa [← ht] at h
  -- Step Blk99: copy bsSv to ab 0 + 1216 (10×w128 + 1×w64), load smhSz, compute mAdd = max svSz smhSz
  unfold dragonBlk99Args
  refine dragonWp_step (blkId := 99) rfl rfl ?_
  -- ops 0..4: load sv+128, sv+144
  d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 128) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 144) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  -- ops 5..8: load svSz (ab 0 + 176), load smhSz (ab 0 + 512)
  d_pure
  refine wp_load_big_size (base := ab 0 + 16#64) (arr := arrSv) (sz := BitVec.ofNat 64 svSz) harrSv
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_size (base := ab 0 + 352#64) (arr := arrSmh) (sz := BitVec.ofNat 64 smhSz) harrSmh
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  -- ops 9..17: reclaim Pup -> ptsToUninit 168 and split into 11 chunks right before first store
  d_pure; d_pure
  refine wpOps_bupd_before_store (Q :=
      ptsToUninit (ab 0 + 1216#64 + 160#64) 8 ∗
      (ptsTo (ab 0 + 16#64) .full bsSv ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ∗
       ptsToUninit (ab 0 + 1216#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 16#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 32#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 48#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 64#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 80#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 96#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 112#64) 16 ∗
       ptsToUninit (ab 0 + 1216#64 + 128#64) 16 ∗ ptsToUninit (ab 0 + 1216#64 + 144#64) 16 ∗
       Pframe)) ?_ ?_
  · refine Entails.trans (by sep_perm)
      (Entails.trans (sepConj_mono hpup (bupd_intro _))
        (Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)))
    exact Entails.trans (sepConj_mono (dragon_split_uninit168_11 (ab 0 + 1216#64) hb_up) Entails.rfl)
      (by sep_perm)
  refine wpOps_cons_store_uninit_erased _ _ _ _ .w64 0 4 _ _ _ _ (ab 0 + 1216#64 + 160#64)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 11 _ _ _ _ (ab 0 + 1216#64 + 128#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 10 _ _ _ _ (ab 0 + 1216#64 + 144#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  -- ops 18..29: load sv+64, sv+80; compute max(smhSz, svSz); store upper+64, upper+80
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 64) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 80) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  iterate 4 d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 7 _ _ _ _ (ab 0 + 1216#64 + 64#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 6 _ _ _ _ (ab 0 + 1216#64 + 80#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  -- ops 30..40: load sv+96, sv+112; store upper+96, upper+112
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 96) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 112) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  iterate 3 d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 6 _ _ _ _ (ab 0 + 1216#64 + 96#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1216#64 + 112#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  -- ops 41..50: load sv+0, sv+16; store upper+0, upper+16
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 0) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 16) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1216#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 1216#64 + 16#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  -- ops 51..61: load sv+32, sv+48; store upper+32, upper+48; cmp ugt max 40
  d_pure
  refine wpOps_conseq (by sep_perm)
    (wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 32) hbsSv_len (by omega)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wp_load_big_w128 (base := ab 0 + 16#64) (bs := bsSv) (off := 48) hbsSv_len (by omega)
    (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 5 _ _ _ _ (ab 0 + 1216#64 + 32#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure; d_pure
  refine wpOps_conseq (by sep_perm)
    (wpOps_cons_store_uninit_erased _ _ _ _ .w128 0 4 _ _ _ _ (ab 0 + 1216#64 + 48#64)
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; bv_omega) ?_)
  d_pure
  apply wpOps_nil_erased
  let mAdd := max smhSz svSz
  have hmAdd_le : mAdd ≤ 40 := by omega
  have hmAdd_pos : 1 ≤ mAdd := by omega
  have hmax := bv64_max_val_eq hsmhSz_le hsvSz_le
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool]
    rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : 40 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : mAdd < 2 ^ 64)]; omega
  d_env
  rw [hmax]; simp only [↓reduceIte]
  -- Rejoin all 11 chunks of upper into ptsTo (ab 0 + 1216) .full bsSv
  have hsz_slice : Arm64.leBytes64 (BitVec.ofNat 64 svSz) = AtomSep.Pure.readSlice bsSv 160 8 :=
    (readSlice_big_size harrSv).symm
  have hrejoin_up :
      (ptsTo (ab 0 + 1216#64 + 48#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 48 16))) ∗
       ptsTo (ab 0 + 1216#64 + 32#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 32 16))) ∗
       ptsTo (ab 0 + 1216#64 + 16#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 16 16))) ∗
       ptsTo (ab 0 + 1216#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 0 16))) ∗
       ptsTo (ab 0 + 1216#64 + 112#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 112 16))) ∗
       ptsTo (ab 0 + 1216#64 + 96#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 96 16))) ∗
       ptsTo (ab 0 + 1216#64 + 80#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 80 16))) ∗
       ptsTo (ab 0 + 1216#64 + 64#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 64 16))) ∗
       ptsTo (ab 0 + 1216#64 + 144#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 144 16))) ∗
       ptsTo (ab 0 + 1216#64 + 128#64) .full (Val.encodeLE .w128 (Val.decodeLE .w128 (AtomSep.Pure.readSlice bsSv 128 16))) ∗
       ptsTo (ab 0 + 1216#64 + 160#64) .full (Arm64.leBytes64 (BitVec.ofNat 64 svSz))) ⊢
        ptsTo (ab 0 + 1216#64) .full bsSv := by
    rw [encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 0 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 16 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 32 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 48 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 64 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 80 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 96 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 112 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 128 hbsSv_len (by omega)),
        encodeLE_w128_decodeLE _ (readSlice_length_16 bsSv 144 hbsSv_len (by omega)),
        hsz_slice]
    exact Entails.trans (by sep_perm) (dragon_join_big_11 (ab 0 + 1216#64) bsSv hb_up hbsSv_len)
  refine dragonWp_conseq (Q :=
      ptsTo (ab 0 + 1216#64) .full bsSv ∗
      ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ∗
      ptsTo (ab 0 + 16#64) .full bsSv ∗ Pframe) ?_ ?_
  · refine Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hrejoin_up Entails.rfl) (by sep_perm))
  -- Blk100 -> Blk101 -> Blk102 (addition loop) -> Blk103..105 -> Blk106
  refine dragonWp_step (blkId := 100) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
    exact bv64_ofNat_ne_zero hmAdd_pos (by omega)
  d_env
  refine dragonWp_step (blkId := 101) rfl rfl ?_
  iterate 6 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [BitVec.zero_or]
  -- Addition loop invariant at Blk102 over rem = mAdd - i down to 1
  have hadd : ∀ (rem : Nat), 1 ≤ rem → rem ≤ mAdd →
      ∀ (arrCur : List (BitVec 32)) (carry : BitVec 64) (harrCur : arrCur.length = 40),
        (carry = 0#64 ∨ carry = 1#64) →
        (∀ j, mAdd - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
        bigVal (arrCur.take (mAdd - rem)) + carry.toNat * 2 ^ (32 * (mAdd - rem)) =
          bigVal (arrSv.take (mAdd - rem)) + bigVal (arrSmh.take (mAdd - rem)) →
        (ptsTo (ab 0 + 1216#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 svSz)) ∗
         ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ∗
         ptsTo (ab 0 + 16#64) .full bsSv ∗ Pframe) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            102 [.int .w64 (ab 0 + 180#64), .int .w64 (BitVec.ofNat 64 mAdd),
                 .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                 .int .w64 10#64, .int .w64 (ab 0 + 16#64),
                 .int .w64 (BitVec.ofNat 64 smlSz), .int .w64 (BitVec.ofNat 64 rem),
                 .int .w64 carry,
                 .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                 .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                 .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                 .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                 .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                 .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                 .int .w64 (ab 0 + 352#64 + BitVec.ofNat 64 (4 * (mAdd - rem))),
                 .int .w64 (BitVec.ofNat 64 cur), .int .w64 (BitVec.ofNat 64 (cur + 1)),
                 .int .w64 (ab 0 + 1216#64 + BitVec.ofNat 64 (4 * (mAdd - rem))),
                 .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                 .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
                 .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 smhSz),
                 .int .w64 (ab 0 + 1408#64), .int .w64 lowOrd] := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr_le arrCur carry harrCur hcarry htail hinv
      let i := mAdd - (r + 1)
      have hi_lt : i < 40 := by omega
      have hi_eq : mAdd - (r + 1) = i := rfl
      refine dragonWp_step (blkId := 102) rfl rfl ?_
      refine wp_load_big_limb (base := ab 0 + 1216#64) (arr := arrCur)
        (sz := BitVec.ofNat 64 svSz) (i := i) harrCur hi_lt
        (by simp [envGet, Val.as64, hi_eq]) ?_
      d_pure; d_pure
      refine wpOps_conseq (by sep_perm)
        (wp_load_big_limb (base := ab 0 + 352#64) (arr := arrSmh)
          (sz := BitVec.ofNat 64 smhSz) (i := i) harrSmh hi_lt
          (by simp [envGet, Val.as64, hi_eq]) ?_)
      iterate 16 d_pure
      have hstep := dragon_add_step_v4 (arrCur[i]'(by omega)) (arrSmh[i]'(by omega)) carry hcarry
      dsimp only at hstep
      rcases hstep with ⟨hcout, hstep_eq⟩
      let cIn : Bool := decide (1 ≤ (carry.truncate 32 &&& 0x1#32).toNat)
      let lo : BitVec 32 := evalAdc .w32 (arrSmh[i]'(by omega)) (arrCur[i]'(by omega)) cIn
      let cout : BitVec 64 := (if !evalAdcCarry .w32 (arrSmh[i]'(by omega)) (arrCur[i]'(by omega)) cIn then 0#32 else 1#32).zeroExtend 64
      have hcIn_eq : (1#32).ule (carry.truncate 32 &&& 1#32) = cIn := dragon_sub_cIn_eq carry
      refine wpOps_conseq (by sep_perm)
        (wp_store_big_limb (base := ab 0 + 1216#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 svSz) (i := i) (v := lo) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq])
          (by simp only [envGet, List.getD_cons_zero, List.getD_cons_succ, hcIn_eq]; rfl) ?_)
      d_pure
      apply wpOps_nil_erased
      let arrNext := arrCur.set i lo
      have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
      have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
        intro j hj1 hj2
        simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
        exact htail j (by omega) hj2
      have hcur_eq_sv : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (by omega) hi_lt
      have hinvNext : bigVal (arrNext.take (i + 1)) + cout.toNat * 2 ^ (32 * (i + 1)) =
          bigVal (arrSv.take (i + 1)) + bigVal (arrSmh.take (i + 1)) := by
        have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
        have ht_sv : arrSv.take (i + 1) = arrSv.take i ++ [arrSv[i]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        have ht_smh : arrSmh.take (i + 1) = arrSmh.take i ++ [arrSmh[i]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [ht_next, ht_sv, ht_smh, bigVal_append, bigVal_append, bigVal_append,
            bigVal_cons, bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
        simp only [List.length_take, harrCur, harrSv, harrSmh, Nat.min_eq_left (by omega : i ≤ 40)]
        have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
          rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
        rw [hpow, ← hcur_eq_sv]
        exact dragon_add_inv_step hinv hstep_eq
      cases r with
      | zero =>
        have hi_m : i + 1 = mAdd := by omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 103) rfl rfl ?_
        iterate 3 d_pure
        apply wpOps_nil_erased
        have htkSv : bigVal (arrSv.take mAdd) = sv := by
          have h := bigVal_take_eq_of_zero_hi harrSv hmAdd_le (Nat.le_refl 40)
            (fun j hj1 hj2 => getElem_bigArr_zero hlSv_len (by omega) hj2)
          rw [List.take_of_length_le (by omega), hvalSv] at h; exact h.symm
        have htkSmh : bigVal (arrSmh.take mAdd) = smh := by
          have h := bigVal_take_eq_of_zero_hi harrSmh hmAdd_le (Nat.le_refl 40)
            (fun j hj1 hj2 => getElem_bigArr_zero hlSmh_len (by omega) hj2)
          rw [List.take_of_length_le (by omega), hvalSmh] at h; exact h.symm
        have hinvM : bigVal (arrNext.take mAdd) + cout.toNat * 2 ^ (32 * mAdd) = sv + smh := by
          rw [← hi_m, hinvNext, hi_m, htkSv, htkSmh]
        have hzeroM : ∀ j, mAdd ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
          intro j hj1 hj2
          rw [htailNext j (by omega) hj2]
          exact getElem_bigArr_zero hlSv_len (by omega) hj2
        by_cases hle_c : 2 ^ 32 ≤ (arrSmh[i]'(by omega)).toNat + (arrCur[i]'(by omega)).toNat + if cIn = true then 1 else 0
        · -- cout = 1#64 -> Blk104 -> Blk105 -> Blk106
          have hcout1 : cout = 1#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
          have hmAdd_lt40 : mAdd < 40 := by
            rcases Nat.lt_or_ge mAdd 40 with hlt | hge40
            · exact hlt
            · exfalso
              have hm40 : mAdd = 40 := by omega
              rw [hm40, hcout1] at hinvM
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.one_mul] at hinvM
              omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne, hcIn_eq]
            simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; decide
          d_env
          refine dragonWp_step (blkId := 104) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
            intro heq
            have ht : (BitVec.ofNat 64 mAdd).toNat = 40 := by rw [heq]; rfl
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega
          d_env
          refine dragonWp_step (blkId := 105) rfl rfl ?_
          iterate 6 d_pure
          refine wp_store_big_limb (base := ab 0 + 1216#64) (arr := arrNext)
            (sz := BitVec.ofNat 64 svSz) (i := mAdd) (v := 1#32) harrNext hmAdd_lt40
            (by simp only [envGet, List.getD_cons_zero, Val.as64]
                rw [bv64_shl2_40 hmAdd_le]; bv_omega)
            (by simp [envGet]) ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
          d_env
          have hm1_eq : BitVec.ofNat 64 mAdd + 1#64 = BitVec.ofNat 64 (mAdd + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
          rw [hm1_eq]
          let arrFinal := arrNext.set mAdd 1#32
          have harrFinal : arrFinal.length = 40 := by simp [arrFinal, harrNext]
          have hzeroFinal : ∀ j, mAdd + 1 ≤ j → (hj : j < 40) → arrFinal[j]'(by omega) = 0#32 := by
            intro j hj1 hj2
            simp only [arrFinal, List.getElem_set_ne (by omega : mAdd ≠ j)]
            exact hzeroM j (by omega) hj2
          have hvalFinal : bigVal arrFinal = sv + smh := by
            have ht1 := bigVal_take_eq_of_zero_hi harrFinal (by omega : mAdd + 1 ≤ 40) (Nat.le_refl 40) hzeroFinal
            rw [List.take_of_length_le (by omega)] at ht1
            rw [ht1]
            have htk : arrFinal.take (mAdd + 1) = arrNext.take mAdd ++ [1#32] := by
              rw [List.take_succ_eq_append_getElem (by omega)]
              simp only [arrFinal, List.take_set_of_le (Nat.le_refl mAdd), List.getElem_set_self]
            rw [htk, bigVal_append, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
            simp only [List.length_take, harrNext, Nat.min_eq_left hmAdd_le,
              BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 32), Nat.mul_one]
            simp only [hcout1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 1 < 2 ^ 64), Nat.one_mul] at hinvM
            exact hinvM
          refine dragonWp_conseq ?_ (hCont arrFinal (mAdd + 1) harrFinal (by omega) hvalFinal hzeroFinal)
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hclose_sv (sepConj_mono hclose_smh Entails.rfl)) (by sep_perm))
        · -- cout = 0#64 -> Blk106 directly
          have hcout0 : cout = 0#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_iff_eq, hcIn_eq]
            simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]; decide
          d_env
          have hvalFinal : bigVal arrNext = sv + smh := by
            have ht := bigVal_take_eq_of_zero_hi harrNext hmAdd_le (Nat.le_refl 40) hzeroM
            rw [List.take_of_length_le (by omega)] at ht
            rw [ht]
            simp only [hcout0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinvM
            exact hinvM
          refine dragonWp_conseq ?_ (hCont arrNext mAdd harrNext hmAdd_le hvalFinal hzeroM)
          exact Entails.trans (by sep_perm)
            (Entails.trans (sepConj_mono hclose_sv (sepConj_mono hclose_smh Entails.rfl)) (by sep_perm))
      | succ r' =>
        have hsub1 : BitVec.ofNat 64 (r' + 1 + 1) - 1#64 = BitVec.ofNat 64 (r' + 1) :=
          bv64_sub1_ofNat (r' + 1)
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
          exact bv64_ofNat_ne_one' (by omega) (by omega)
        d_env
        have hstep_i : mAdd - (r' + 1) = i + 1 := by omega
        have hlhs_add := bv64_addr_add4 (ab 0) 1216 i
        have hrhs_add := bv64_addr_add4 (ab 0) 352 i
        simp only [hcIn_eq, hsub1]
        rw [hlhs_add, hrhs_add, ← hstep_i]
        by_cases hle_c : 2 ^ 32 ≤ (arrSmh[i]'(by omega)).toNat + (arrCur[i]'(by omega)).toNat + if cIn = true then 1 else 0
        · have hcout1 : cout = 1#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_true hle_c]; rfl
          rw [hcout1] at hinvNext
          simp only [decide_eq_true hle_c, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact dragonWp_conseq (by sep_perm)
            (ih (by omega) (by omega) arrNext 1#64 harrNext (Or.inr rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext))
        · have hcout0 : cout = 0#64 := by dsimp only [cout, evalAdcCarry, W.bits]; simp only [decide_eq_false hle_c]; rfl
          rw [hcout0] at hinvNext
          simp only [decide_eq_false hle_c, Bool.not_false, ↓reduceIte]
          exact dragonWp_conseq (by sep_perm)
            (ih (by omega) (by omega) arrNext 0#64 harrNext (Or.inl rfl)
              (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext))
  have h0_sub : mAdd - mAdd = 0 := Nat.sub_self mAdd
  have h0_up : ab 0 + 1408#64 - 192#64 = ab 0 + 1216#64 + BitVec.ofNat 64 (4 * (mAdd - mAdd)) := by
    rw [h0_sub]; bv_omega
  have h0_smh : ab 0 + BitVec.ofInt 64 352 = ab 0 + 352#64 + BitVec.ofNat 64 (4 * (mAdd - mAdd)) := by
    rw [h0_sub]; bv_omega
  rw [h0_up, h0_smh]
  exact hadd mAdd hmAdd_pos (Nat.le_refl _) arrSv 0#64 harrSv (Or.inl rfl)
    (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])

/-! ## 3. `Blk113..Blk130 + Blk48 -> Blk49`: Multiply `sv, sml, smh` by 10 -/

@[expose] def dragonBlk113Args (base bufPtr : BitVec 64) (inclusive : Bool)
    (bufLen sc cur1 svSz smlSz smhSz : Nat) : List Val :=
  [.int .w64 (base + 180#64), .int .w64 (base + 1212#64), .int .w64 (base + 516#64),
   .int .w64 10#64, .int .w64 (base + 16#64), .int .w64 (BitVec.ofNat 64 smlSz),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
   .int .w64 (base + 1036#64), .int .w64 (base + 860#64), .int .w64 (base + 684#64),
   .int .w64 (base + 184#64), .int .w64 (base + 520#64),
   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
   .int .w64 (BitVec.ofNat 64 cur1),
   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
   .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 smhSz),
   .int .w64 (base + 1408#64)]

theorem dragon_blk113_to_49_ok {onExit : ProcessOutcome → Prop} {ab : AllocaId → BitVec 64}
    {sretPtr decodedPtr bufPtr : BitVec 64} {dq : Dfrac}
    {mant minus plus : BitVec 64} {exp : BitVec 16} {inclusive : Bool} {bufLen : Nat}
    {sc cur1 sv svSz sml smlSz smh smhSz : Nat} {Pframe : SepProp}
    (hsc8_lt : 8 * sc < 2 ^ 1280)
    (hsvSz_pos : 1 ≤ svSz) (hsvSz_le : svSz ≤ 40)
    (hsmlSz_pos : 1 ≤ smlSz) (hsmlSz_le : smlSz ≤ 40)
    (hsmhSz_pos : 1 ≤ smhSz) (hsmhSz_le : smhSz ≤ 40)
    (hsv10 : sv * 10 < 2 ^ 1280) (hsml10 : sml * 10 < 2 ^ 1280) (hsmh10 : smh * 10 < 2 ^ 1280)
    (hCont : ∀ (svSz' smlSz' smhSz' : Nat),
      1 ≤ svSz' → svSz' ≤ 40 → 1 ≤ smlSz' → smlSz' ≤ 40 → 1 ≤ smhSz' → smhSz' ≤ 40 →
      (Big32x40RawOwn (ab 0 + 16#64) (sv * 10) svSz' ∗
       Big32x40RawOwn (ab 0 + 184#64) (sml * 10) smlSz' ∗
       Big32x40RawOwn (ab 0 + 352#64) (smh * 10) smhSz' ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          49 (dragonBlk49Args (ab 0) bufPtr inclusive bufLen sc cur1 svSz'
              (max (bigOfNat (8 * sc)).length svSz'))) :
    (Big32x40RawOwn (ab 0 + 16#64) sv svSz ∗
     Big32x40RawOwn (ab 0 + 184#64) sml smlSz ∗
     Big32x40RawOwn (ab 0 + 352#64) smh smhSz ∗ Pframe) ⊢
      dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
        113 (dragonBlk113Args (ab 0) bufPtr inclusive bufLen sc cur1 svSz smlSz smhSz) := by
  have hsc8_len_le : (bigOfNat (8 * sc)).length ≤ 40 :=
    bigOfNat_length_le_iff.mpr (by simpa using hsc8_lt)
  have hopen_raw : ∀ {ptr : BitVec 64} {v sz : Nat},
      Big32x40RawOwn ptr v sz ⊢
        ∃ₛ limbs : List (BitVec 32),
          ⌜ptr.toNat + 168 ≤ 2 ^ 64 ∧ limbs.length = sz ∧ sz ≤ 40 ∧ bigVal limbs = v⌝ ∗
          ptsTo ptr .full (bigBufBytes (limbs ++ List.replicate (40 - sz) 0#32) (BitVec.ofNat 64 sz)) := by
    intro ptr v sz
    unfold Big32x40RawOwn
    refine sepExists_mono fun limbs => ?_
    apply pure_sepConj_elim_left; rintro ⟨hb, hl, hs, hv⟩
    rw [dragon_raw_open_eq hl hs]
    exact Entails.trans (by sep_perm) (sepConj_mono (pure_intro (P := emp) ⟨hb, hl, hs, hv⟩) Entails.rfl)
  -- Open all three raw bignums
  refine dragonWp_conseq (Q :=
      (∃ₛ lSv : List (BitVec 32),
        ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
        ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz))) ∗
      ((∃ₛ lSml : List (BitVec 32),
        ⌜(ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 ∧ lSml.length = smlSz ∧ smlSz ≤ 40 ∧ bigVal lSml = sml⌝ ∗
        ptsTo (ab 0 + 184#64) .full (bigBufBytes (lSml ++ List.replicate (40 - smlSz) 0#32) (BitVec.ofNat 64 smlSz))) ∗
       (∃ₛ lSmh : List (BitVec 32),
        ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ lSmh.length = smhSz ∧ smhSz ≤ 40 ∧ bigVal lSmh = smh⌝ ∗
        ptsTo (ab 0 + 352#64) .full (bigBufBytes (lSmh ++ List.replicate (40 - smhSz) 0#32) (BitVec.ofNat 64 smhSz))) ∗
       Pframe))
    (sepConj_mono hopen_raw (sepConj_mono hopen_raw (sepConj_mono hopen_raw Entails.rfl))) ?_
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun lSv => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 16#64).toNat + 168 ≤ 2 ^ 64 ∧ lSv.length = svSz ∧ svSz ≤ 40 ∧ bigVal lSv = sv⌝ ∗
      ((∃ₛ lSml : List (BitVec 32),
        ⌜(ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 ∧ lSml.length = smlSz ∧ smlSz ≤ 40 ∧ bigVal lSml = sml⌝ ∗
        ptsTo (ab 0 + 184#64) .full (bigBufBytes (lSml ++ List.replicate (40 - smlSz) 0#32) (BitVec.ofNat 64 smlSz))) ∗
       (∃ₛ lSmh : List (BitVec 32),
        ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ lSmh.length = smhSz ∧ smhSz ≤ 40 ∧ bigVal lSmh = smh⌝ ∗
        ptsTo (ab 0 + 352#64) .full (bigBufBytes (lSmh ++ List.replicate (40 - smhSz) 0#32) (BitVec.ofNat 64 smhSz))) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       Pframe)) (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sv, hlSv_len, _, hlSv_val⟩
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun lSml => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 184#64).toNat + 168 ≤ 2 ^ 64 ∧ lSml.length = smlSz ∧ smlSz ≤ 40 ∧ bigVal lSml = sml⌝ ∗
      ((∃ₛ lSmh : List (BitVec 32),
        ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ lSmh.length = smhSz ∧ smhSz ≤ 40 ∧ bigVal lSmh = smh⌝ ∗
        ptsTo (ab 0 + 352#64) .full (bigBufBytes (lSmh ++ List.replicate (40 - smhSz) 0#32) (BitVec.ofNat 64 smhSz))) ∗
       ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes (lSml ++ List.replicate (40 - smlSz) 0#32) (BitVec.ofNat 64 smlSz)) ∗
       Pframe)) (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_sml, hlSml_len, _, hlSml_val⟩
  refine dragonWp_conseq (Entails.of_eq (sepExists_sepConj_left _ _)) (dragonWp_exists_left fun lSmh => ?_)
  refine dragonWp_conseq (Q :=
      ⌜(ab 0 + 352#64).toNat + 168 ≤ 2 ^ 64 ∧ lSmh.length = smhSz ∧ smhSz ≤ 40 ∧ bigVal lSmh = smh⌝ ∗
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes (lSv ++ List.replicate (40 - svSz) 0#32) (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes (lSml ++ List.replicate (40 - smlSz) 0#32) (BitVec.ofNat 64 smlSz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes (lSmh ++ List.replicate (40 - smhSz) 0#32) (BitVec.ofNat 64 smhSz)) ∗
       Pframe)) (by sep_perm) (dragonWp_pure_left ?_)
  rintro ⟨hb_smh, hlSmh_len, _, hlSmh_val⟩
  let arrSv := lSv ++ List.replicate (40 - svSz) 0#32
  let arrSml := lSml ++ List.replicate (40 - smlSz) 0#32
  let arrSmh := lSmh ++ List.replicate (40 - smhSz) 0#32
  have harrSv : arrSv.length = 40 := by simp [arrSv, hlSv_len]; omega
  have harrSml : arrSml.length = 40 := by simp [arrSml, hlSml_len]; omega
  have harrSmh : arrSmh.length = 40 := by simp [arrSmh, hlSmh_len]; omega
  have htkSv : bigVal (arrSv.take svSz) = sv := by
    rw [show arrSv.take svSz = lSv by simp [arrSv, hlSv_len]]; exact hlSv_val
  have htkSml : bigVal (arrSml.take smlSz) = sml := by
    rw [show arrSml.take smlSz = lSml by simp [arrSml, hlSml_len]]; exact hlSml_val
  have htkSmh : bigVal (arrSmh.take smhSz) = smh := by
    rw [show arrSmh.take smhSz = lSmh by simp [arrSmh, hlSmh_len]]; exact hlSmh_val
  -- Helper: finish `Blk48 -> Blk49`
  have hblk48 : ∀ (svSz' smlSz' smhSz' : Nat) (arrSmh' : List (BitVec 32)) (harrSmh' : arrSmh'.length = 40),
      1 ≤ svSz' → svSz' ≤ 40 → 1 ≤ smlSz' → smlSz' ≤ 40 → 1 ≤ smhSz' → smhSz' ≤ 40 →
      bigVal (arrSmh'.take smhSz') = smh * 10 →
      (∀ j, smhSz' ≤ j → (hj : j < 40) → arrSmh'[j]'(by omega) = 0#32) →
      (Big32x40RawOwn (ab 0 + 16#64) (sv * 10) svSz' ∗
       Big32x40RawOwn (ab 0 + 184#64) (sml * 10) smlSz' ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh' (BitVec.ofNat 64 smhSz)) ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          48 [.int .w64 (ab 0 + 180#64), .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
              .int .w64 10#64, .int .w64 (ab 0 + 16#64),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
              .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
              .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
              .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
              .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
              .int .w64 (BitVec.ofNat 64 cur1),
              .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
              .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
              .int .w64 (BitVec.ofNat 64 svSz'), .int .w64 (BitVec.ofNat 64 smhSz'),
              .int .w64 (ab 0 + 1408#64)] := by
    intro svSz' smlSz' smhSz' arrSmh' harrSmh' h1 h2 h3 h4 h5 h6 hvSmh' hzSmh'
    refine dragonWp_step (blkId := 48) rfl rfl ?_
    d_pure
    refine wpOps_conseq (by sep_perm)
      (wp_store_big_size (base := ab 0 + 352#64) (arr := arrSmh') (sz := BitVec.ofNat 64 smhSz)
        (sz' := BitVec.ofNat 64 smhSz') harrSmh'
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl)
        (by simp [envGet]) ?_)
    iterate 4 d_pure
    apply wpOps_nil_erased
    let m8' := max (bigOfNat (8 * sc)).length svSz'
    have hm8'_le : m8' ≤ 40 := by omega
    have hmax := bv64_max_val_eq hsc8_len_le h2
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, BitVec.ule, decide_eq_false_iff_not]
      rw [hmax]; simp only [↓reduceIte, ↓reduceDIte, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : 41 < 2 ^ 64), Nat.mod_eq_of_lt (by omega : m8' < 2 ^ 64)]; omega
    d_env
    rw [hmax]; simp only [↓reduceIte]
    have hclose_smh' : ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh' (BitVec.ofNat 64 smhSz')) ⊢
        Big32x40RawOwn (ab 0 + 352#64) (smh * 10) smhSz' := by
      have h := dragon_rw_to_raw hb_smh harrSmh' h6 hzSmh'
      rwa [hvSmh'] at h
    refine dragonWp_conseq ?_ (hCont svSz' smlSz' smhSz' h1 h2 h3 h4 h5 h6)
    exact Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hclose_smh' Entails.rfl) (by sep_perm))
  -- Helper: `Blk125..130` (`smh *= 10` -> `Blk48`)
  have hblk125 : ∀ (svSz' smlSz' : Nat) (arrSml' : List (BitVec 32)) (harrSml' : arrSml'.length = 40),
      1 ≤ svSz' → svSz' ≤ 40 → 1 ≤ smlSz' → smlSz' ≤ 40 →
      bigVal (arrSml'.take smlSz') = sml * 10 →
      (∀ j, smlSz' ≤ j → (hj : j < 40) → arrSml'[j]'(by omega) = 0#32) →
      (Big32x40RawOwn (ab 0 + 16#64) (sv * 10) svSz' ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml' (BitVec.ofNat 64 smlSz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          125 (dragonBlk113Args (ab 0) bufPtr inclusive bufLen sc cur1 svSz' smlSz' smhSz) := by
    intro svSz' smlSz' arrSml' harrSml' h1 h2 h3 h4 hvSml' hzSml'
    unfold dragonBlk113Args
    refine dragonWp_step (blkId := 125) rfl rfl ?_
    d_pure
    refine wpOps_conseq (by sep_perm)
      (wp_store_big_size (base := ab 0 + 184#64) (arr := arrSml') (sz := BitVec.ofNat 64 smlSz)
        (sz' := BitVec.ofNat 64 smlSz') harrSml'
        (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl)
        (by simp [envGet]) ?_)
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hsmhSz_pos (by omega)
    d_env
    have hclose_sml' : ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml' (BitVec.ofNat 64 smlSz')) ⊢
        Big32x40RawOwn (ab 0 + 184#64) (sml * 10) smlSz' := by
      have h := dragon_rw_to_raw hb_sml harrSml' h4 hzSml'
      rwa [hvSml'] at h
    refine dragonWp_conseq
      (Entails.trans (by sep_perm) (Entails.trans (sepConj_mono hclose_sml' Entails.rfl) (by sep_perm))) ?_
    refine dragonWp_step (blkId := 126) rfl rfl ?_
    iterate 4 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [bv64_shl2_40 hsmhSz_le]
    -- Blk127 loop for smh *= 10
    have hloop3 : ∀ (rem : Nat), 1 ≤ rem → rem ≤ smhSz →
        ∀ (arrCur : List (BitVec 32)) (carry : BitVec 64) (harrCur : arrCur.length = 40),
          carry.toNat < 2 ^ 32 →
          (∀ j, smhSz - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSmh[j]'(by omega)) →
          bigVal (arrCur.take (smhSz - rem)) + carry.toNat * 2 ^ (32 * (smhSz - rem)) =
            bigVal (arrSmh.take (smhSz - rem)) * 10 →
          (ptsTo (ab 0 + 352#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 smhSz)) ∗
           Big32x40RawOwn (ab 0 + 16#64) (sv * 10) svSz' ∗
           Big32x40RawOwn (ab 0 + 184#64) (sml * 10) smlSz' ∗ Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              127 [.int .w64 (ab 0 + 180#64),
                   .int .w64 (ab 0 + 352#64 + BitVec.ofNat 64 (4 * (smhSz - rem))),
                   .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                   .int .w64 10#64, .int .w64 (ab 0 + 16#64),
                   .int .w64 carry, .int .w64 (BitVec.ofNat 64 (4 * rem)),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                   .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                   .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                   .int .w64 (BitVec.ofNat 64 cur1),
                   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
                   .int .w64 (BitVec.ofNat 64 svSz'), .int .w64 (BitVec.ofNat 64 smhSz),
                   .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur carry harrCur hcarry htail hinv
        let i := smhSz - (r + 1)
        have hi_lt : i < 40 := by omega
        have hi_eq : smhSz - (r + 1) = i := rfl
        refine dragonWp_step (blkId := 127) rfl rfl ?_
        refine wp_load_big_limb (base := ab 0 + 352#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 smhSz) (i := i) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq]) ?_
        iterate 12 d_pure
        have h10 : BitVec.zeroExtend 64 (BitVec.truncate 32 (10#64 : BitVec 64)) = 10#64 := by decide
        have hstep := dragon_mul10_step_eq (arrCur[i]'(by omega)) carry hcarry
        dsimp only at hstep
        rcases hstep with ⟨hcout_lt, hstep_eq⟩
        let prod : BitVec 64 := carry + (arrCur[i]'(by omega)).zeroExtend 64 * 0xa#64
        let lo : BitVec 32 := prod.truncate 32
        let cout : BitVec 64 := prod >>> ((32#64 : BitVec 64).toNat % 64)
        refine wp_store_big_limb (base := ab 0 + 352#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 smhSz) (i := i) (v := lo) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq])
          (by simp [envGet]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        let arrNext := arrCur.set i lo
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSmh[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
          exact htail j (by omega) hj2
        have hcur_eq : arrCur[i]'(by omega) = arrSmh[i]'(by omega) := htail i (by omega) hi_lt
        have hinvNext : bigVal (arrNext.take (i + 1)) + cout.toNat * 2 ^ (32 * (i + 1)) =
            bigVal (arrSmh.take (i + 1)) * 10 := by
          have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
            simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
          have ht_orig : arrSmh.take (i + 1) = arrSmh.take i ++ [arrSmh[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [ht_next, ht_orig, bigVal_append, bigVal_append,
              bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
          simp only [List.length_take, harrCur, harrSmh, Nat.min_eq_left (by omega : i ≤ 40)]
          have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
            rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [hpow, ← hcur_eq]
          exact dragon_mul10_inv_step hinv hstep_eq
        cases r with
        | zero =>
          have hi_m : i + 1 = smhSz := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]) rfl ?_
          d_env
          refine dragonWp_step (blkId := 128) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          have hinvM : bigVal (arrNext.take smhSz) + cout.toNat * 2 ^ (32 * smhSz) = smh * 10 := by
            rw [← hi_m, hinvNext, hi_m, htkSmh]
          have hzeroM : ∀ j, smhSz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
            intro j hj1 hj2
            rw [htailNext j (by omega) hj2]
            exact getElem_bigArr_zero hlSmh_len hj1 hj2
          by_cases hc0 : cout = 0#64
          · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp [envGet, Val.asBool]; exact hc0) rfl ?_
            d_env
            have hv0 : bigVal (arrNext.take smhSz) = smh * 10 := by
              simp only [hc0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinvM
              exact hinvM
            exact dragonWp_conseq (by sep_perm)
              (hblk48 svSz' smlSz' smhSz arrNext harrNext h1 h2 h3 h4 hsmhSz_pos hsmhSz_le hv0 hzeroM)
          · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp [envGet, Val.asBool]; exact hc0) rfl ?_
            d_env
            have hfin := (dragon_mul10_raw_finish harrNext hsmhSz_le hcout_lt hinvM hsmh10).2 hc0
            have hlt40 : smhSz < 40 := hfin.1
            refine dragonWp_step (blkId := 129) rfl rfl ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
            · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
              intro heq
              have ht : (BitVec.ofNat 64 smhSz).toNat = 40 := by rw [heq]; rfl
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega
            d_env
            refine dragonWp_step (blkId := 130) rfl rfl ?_
            iterate 5 d_pure
            refine wp_store_big_limb (base := ab 0 + 352#64) (arr := arrNext)
              (sz := BitVec.ofNat 64 smhSz) (i := smhSz) (v := cout.truncate 32) harrNext hlt40
              (by simp only [envGet, Val.as64]
                  rw [bv64_shl2_40 hsmhSz_le]; rfl)
              (by simp [envGet]; rfl) ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
            d_env
            have hm1_eq : BitVec.ofNat 64 smhSz + 1#64 = BitVec.ofNat 64 (smhSz + 1) := by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
            rw [hm1_eq]
            exact dragonWp_conseq (by sep_perm)
              (hblk48 svSz' smlSz' (smhSz + 1) (arrNext.set smhSz (cout.truncate 32))
                (by simp [harrNext]) h1 h2 h3 h4 (by omega) (by omega) hfin.2
                (fun j hj1 hj2 => by
                  rw [List.getElem_set_ne (by omega : smhSz ≠ j)]
                  exact hzeroM j (by omega) hj2))
        | succ r' =>
          have hsub4 := bv64_4_succ_sub4 (r' + 1) (by omega)
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_4_ne_4 (by omega) (by omega)
          d_env
          have hstep_i : smhSz - (r' + 1) = i + 1 := by omega
          have hptr_add := bv64_addr_add4 (ab 0) 352 i
          rw [hptr_add, hsub4, ← hstep_i, h10]
          exact ih (by omega) (by omega) arrNext cout harrNext hcout_lt
            (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    have h0_sub : smhSz - smhSz = 0 := Nat.sub_self smhSz
    have h0_ptr : ab 0 + BitVec.ofInt 64 352 = ab 0 + 352#64 + BitVec.ofNat 64 (4 * (smhSz - smhSz)) := by
      rw [h0_sub]; bv_omega
    rw [h0_ptr]
    exact dragonWp_conseq (by sep_perm)
      (hloop3 smhSz hsmhSz_pos (Nat.le_refl _) arrSmh 0#64 harrSmh (by decide)
        (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil]))
  -- Helper: `Blk119..124` (`sml *= 10` -> `Blk125`)
  have hblk119 : ∀ (svSz' : Nat) (arrSv' : List (BitVec 32)) (harrSv' : arrSv'.length = 40),
      1 ≤ svSz' → svSz' ≤ 40 →
      bigVal (arrSv'.take svSz') = sv * 10 →
      (∀ j, svSz' ≤ j → (hj : j < 40) → arrSv'[j]'(by omega) = 0#32) →
      (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv' (BitVec.ofNat 64 svSz)) ∗
       ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ∗
       ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ∗ Pframe) ⊢
        dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
          119 (dragonBlk113Args (ab 0) bufPtr inclusive bufLen sc cur1 svSz' smlSz smhSz) := by
    intro svSz' arrSv' harrSv' h1 h2 hvSv' hzSv'
    unfold dragonBlk113Args
    refine dragonWp_step (blkId := 119) rfl rfl ?_
    d_pure
    refine wp_store_big_size (base := ab 0 + 16#64) (arr := arrSv') (sz := BitVec.ofNat 64 svSz)
      (sz' := BitVec.ofNat 64 svSz') harrSv'
      (by simp only [envGet, List.getD_cons_zero, Val.as64]; rw [BitVec.add_assoc]; rfl)
      (by simp [envGet]) ?_
    d_pure; d_pure
    apply wpOps_nil_erased
    refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
    · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
      exact bv64_ofNat_ne_zero hsmlSz_pos (by omega)
    d_env
    have hclose_sv' : ptsTo (ab 0 + 16#64) .full (bigBufBytes arrSv' (BitVec.ofNat 64 svSz')) ⊢
        Big32x40RawOwn (ab 0 + 16#64) (sv * 10) svSz' := by
      have h := dragon_rw_to_raw hb_sv harrSv' h2 hzSv'
      rwa [hvSv'] at h
    refine dragonWp_conseq (sepConj_mono hclose_sv' Entails.rfl) ?_
    refine dragonWp_step (blkId := 120) rfl rfl ?_
    iterate 4 d_pure
    apply wpOps_nil_erased
    refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
    d_env
    rw [bv64_shl2_40 hsmlSz_le]
    -- Blk121 loop for sml *= 10
    have hloop2 : ∀ (rem : Nat), 1 ≤ rem → rem ≤ smlSz →
        ∀ (arrCur : List (BitVec 32)) (carry : BitVec 64) (harrCur : arrCur.length = 40),
          carry.toNat < 2 ^ 32 →
          (∀ j, smlSz - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSml[j]'(by omega)) →
          bigVal (arrCur.take (smlSz - rem)) + carry.toNat * 2 ^ (32 * (smlSz - rem)) =
            bigVal (arrSml.take (smlSz - rem)) * 10 →
          (ptsTo (ab 0 + 184#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 smlSz)) ∗
           Big32x40RawOwn (ab 0 + 16#64) (sv * 10) svSz' ∗
           ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ∗ Pframe) ⊢
            dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
              121 [.int .w64 (ab 0 + 180#64),
                   .int .w64 (ab 0 + 184#64 + BitVec.ofNat 64 (4 * (smlSz - rem))),
                   .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                   .int .w64 10#64, .int .w64 (ab 0 + 16#64),
                   .int .w64 (BitVec.ofNat 64 smlSz),
                   .int .w64 carry, .int .w64 (BitVec.ofNat 64 (4 * rem)),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                   .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                   .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                   .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                   .int .w64 (BitVec.ofNat 64 cur1),
                   .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                   .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
                   .int .w64 (BitVec.ofNat 64 svSz'), .int .w64 (BitVec.ofNat 64 smhSz),
                   .int .w64 (ab 0 + 1408#64)] := by
      intro rem
      induction rem with
      | zero => intro h; omega
      | succ r ih =>
        intro _ hr_le arrCur carry harrCur hcarry htail hinv
        let i := smlSz - (r + 1)
        have hi_lt : i < 40 := by omega
        have hi_eq : smlSz - (r + 1) = i := rfl
        refine dragonWp_step (blkId := 121) rfl rfl ?_
        refine wp_load_big_limb (base := ab 0 + 184#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 smlSz) (i := i) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq]) ?_
        iterate 12 d_pure
        have h10 : BitVec.zeroExtend 64 (BitVec.truncate 32 (10#64 : BitVec 64)) = 10#64 := by decide
        have hstep := dragon_mul10_step_eq (arrCur[i]'(by omega)) carry hcarry
        dsimp only at hstep
        rcases hstep with ⟨hcout_lt, hstep_eq⟩
        let prod : BitVec 64 := carry + (arrCur[i]'(by omega)).zeroExtend 64 * 0xa#64
        let lo : BitVec 32 := prod.truncate 32
        let cout : BitVec 64 := prod >>> ((32#64 : BitVec 64).toNat % 64)
        refine wp_store_big_limb (base := ab 0 + 184#64) (arr := arrCur)
          (sz := BitVec.ofNat 64 smlSz) (i := i) (v := lo) harrCur hi_lt
          (by simp [envGet, Val.as64, hi_eq])
          (by simp [envGet]; rfl) ?_
        d_pure
        apply wpOps_nil_erased
        let arrNext := arrCur.set i lo
        have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
        have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSml[j]'(by omega) := by
          intro j hj1 hj2
          simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
          exact htail j (by omega) hj2
        have hcur_eq : arrCur[i]'(by omega) = arrSml[i]'(by omega) := htail i (by omega) hi_lt
        have hinvNext : bigVal (arrNext.take (i + 1)) + cout.toNat * 2 ^ (32 * (i + 1)) =
            bigVal (arrSml.take (i + 1)) * 10 := by
          have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
            rw [List.take_succ_eq_append_getElem (by omega)]
            simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
          have ht_orig : arrSml.take (i + 1) = arrSml.take i ++ [arrSml[i]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          rw [ht_next, ht_orig, bigVal_append, bigVal_append,
              bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
          simp only [List.length_take, harrCur, harrSml, Nat.min_eq_left (by omega : i ≤ 40)]
          have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
            rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
          rw [hpow, ← hcur_eq]
          exact dragon_mul10_inv_step hinv hstep_eq
        cases r with
        | zero =>
          have hi_m : i + 1 = smlSz := by omega
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]) rfl ?_
          d_env
          refine dragonWp_step (blkId := 122) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          have hinvM : bigVal (arrNext.take smlSz) + cout.toNat * 2 ^ (32 * smlSz) = sml * 10 := by
            rw [← hi_m, hinvNext, hi_m, htkSml]
          have hzeroM : ∀ j, smlSz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
            intro j hj1 hj2
            rw [htailNext j (by omega) hj2]
            exact getElem_bigArr_zero hlSml_len hj1 hj2
          by_cases hc0 : cout = 0#64
          · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp [envGet, Val.asBool]; exact hc0) rfl ?_
            d_env
            have hv0 : bigVal (arrNext.take smlSz) = sml * 10 := by
              simp only [hc0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinvM
              exact hinvM
            exact dragonWp_conseq (by sep_perm)
              (hblk125 svSz' smlSz arrNext harrNext h1 h2 hsmlSz_pos hsmlSz_le hv0 hzeroM)
          · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
              (by simp [envGet, Val.asBool]; exact hc0) rfl ?_
            d_env
            have hfin := (dragon_mul10_raw_finish harrNext hsmlSz_le hcout_lt hinvM hsml10).2 hc0
            have hlt40 : smlSz < 40 := hfin.1
            refine dragonWp_step (blkId := 123) rfl rfl ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
            · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
              intro heq
              have ht : (BitVec.ofNat 64 smlSz).toNat = 40 := by rw [heq]; rfl
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega
            d_env
            refine dragonWp_step (blkId := 124) rfl rfl ?_
            iterate 4 d_pure
            refine wp_store_big_limb (base := ab 0 + 184#64) (arr := arrNext)
              (sz := BitVec.ofNat 64 smlSz) (i := smlSz) (v := cout.truncate 32) harrNext hlt40
              (by simp only [envGet, Val.as64]
                  rw [bv64_shl2_40 hsmlSz_le]; rfl)
              (by simp [envGet]; rfl) ?_
            d_pure; d_pure
            apply wpOps_nil_erased
            refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
            d_env
            have hm1_eq : BitVec.ofNat 64 smlSz + 1#64 = BitVec.ofNat 64 (smlSz + 1) := by
              rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
            rw [hm1_eq]
            exact dragonWp_conseq (by sep_perm)
              (hblk125 svSz' (smlSz + 1) (arrNext.set smlSz (cout.truncate 32))
                (by simp [harrNext]) h1 h2 (by omega) (by omega) hfin.2
                (fun j hj1 hj2 => by
                  rw [List.getElem_set_ne (by omega : smlSz ≠ j)]
                  exact hzeroM j (by omega) hj2))
        | succ r' =>
          have hsub4 := bv64_4_succ_sub4 (r' + 1) (by omega)
          refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
            exact bv64_4_ne_4 (by omega) (by omega)
          d_env
          have hstep_i : smlSz - (r' + 1) = i + 1 := by omega
          have hptr_add := bv64_addr_add4 (ab 0) 184 i
          rw [hptr_add, hsub4, ← hstep_i, h10]
          exact ih (by omega) (by omega) arrNext cout harrNext hcout_lt
            (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
    have h0_sub : smlSz - smlSz = 0 := Nat.sub_self smlSz
    have h0_ptr : ab 0 + BitVec.ofInt 64 184 = ab 0 + 184#64 + BitVec.ofNat 64 (4 * (smlSz - smlSz)) := by
      rw [h0_sub]; bv_omega
    rw [h0_ptr]
    exact dragonWp_conseq (by sep_perm)
      (hloop2 smlSz hsmlSz_pos (Nat.le_refl _) arrSml 0#64 harrSml (by decide)
        (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil]))
  -- Enter `Blk113..118` (`sv *= 10` -> `Blk119`)
  unfold dragonBlk113Args
  refine dragonWp_step (blkId := 113) rfl rfl ?_
  d_pure; d_pure
  apply wpOps_nil_erased
  refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
  · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
    exact bv64_ofNat_ne_zero hsvSz_pos (by omega)
  d_env
  refine dragonWp_step (blkId := 114) rfl rfl ?_
  iterate 4 d_pure
  apply wpOps_nil_erased
  refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
  d_env
  rw [bv64_shl2_40 hsvSz_le]
  -- Blk115 loop for sv *= 10
  have hloop1 : ∀ (rem : Nat), 1 ≤ rem → rem ≤ svSz →
      ∀ (arrCur : List (BitVec 32)) (carry : BitVec 64) (harrCur : arrCur.length = 40),
        carry.toNat < 2 ^ 32 →
        (∀ j, svSz - rem ≤ j → (hj : j < 40) → arrCur[j]'(by omega) = arrSv[j]'(by omega)) →
        bigVal (arrCur.take (svSz - rem)) + carry.toNat * 2 ^ (32 * (svSz - rem)) =
          bigVal (arrSv.take (svSz - rem)) * 10 →
        (ptsTo (ab 0 + 16#64) .full (bigBufBytes arrCur (BitVec.ofNat 64 svSz)) ∗
         ptsTo (ab 0 + 184#64) .full (bigBufBytes arrSml (BitVec.ofNat 64 smlSz)) ∗
         ptsTo (ab 0 + 352#64) .full (bigBufBytes arrSmh (BitVec.ofNat 64 smhSz)) ∗ Pframe) ⊢
          dragonWp onExit ab sretPtr decodedPtr bufPtr dq mant minus plus exp inclusive bufLen
            115 [.int .w64 (ab 0 + 180#64),
                 .int .w64 (ab 0 + 16#64 + BitVec.ofNat 64 (4 * (svSz - rem))),
                 .int .w64 (ab 0 + 1212#64), .int .w64 (ab 0 + 516#64),
                 .int .w64 10#64, .int .w64 (ab 0 + 16#64),
                 .int .w64 (BitVec.ofNat 64 smlSz),
                 .int .w64 carry, .int .w64 (BitVec.ofNat 64 (4 * rem)),
                 .int .w64 (BitVec.ofNat 64 (bigOfNat (8 * sc)).length),
                 .int .w64 (BitVec.ofNat 64 (bigOfNat (4 * sc)).length),
                 .int .w64 (BitVec.ofNat 64 (bigOfNat (2 * sc)).length),
                 .int .w64 (ab 0 + 1036#64), .int .w64 (ab 0 + 860#64), .int .w64 (ab 0 + 684#64),
                 .int .w64 (ab 0 + 184#64), .int .w64 (ab 0 + 520#64),
                 .int .w64 (BitVec.ofNat 64 bufLen), .int .w64 bufPtr,
                 .int .w64 (BitVec.ofNat 64 cur1),
                 .int .w64 (BitVec.ofNat 64 (if inclusive then 1 else 0)),
                 .int .w64 (BitVec.ofNat 64 (bigOfNat sc).length),
                 .int .w64 (BitVec.ofNat 64 svSz), .int .w64 (BitVec.ofNat 64 smhSz),
                 .int .w64 (ab 0 + 1408#64)] := by
    intro rem
    induction rem with
    | zero => intro h; omega
    | succ r ih =>
      intro _ hr_le arrCur carry harrCur hcarry htail hinv
      let i := svSz - (r + 1)
      have hi_lt : i < 40 := by omega
      have hi_eq : svSz - (r + 1) = i := rfl
      refine dragonWp_step (blkId := 115) rfl rfl ?_
      refine wp_load_big_limb (base := ab 0 + 16#64) (arr := arrCur)
        (sz := BitVec.ofNat 64 svSz) (i := i) harrCur hi_lt
        (by simp [envGet, Val.as64, hi_eq]) ?_
      iterate 12 d_pure
      have h10 : BitVec.zeroExtend 64 (BitVec.truncate 32 (10#64 : BitVec 64)) = 10#64 := by decide
      have hstep := dragon_mul10_step_eq (arrCur[i]'(by omega)) carry hcarry
      dsimp only at hstep
      rcases hstep with ⟨hcout_lt, hstep_eq⟩
      let prod : BitVec 64 := carry + (arrCur[i]'(by omega)).zeroExtend 64 * 0xa#64
      let lo : BitVec 32 := prod.truncate 32
      let cout : BitVec 64 := prod >>> ((32#64 : BitVec 64).toNat % 64)
      refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrCur)
        (sz := BitVec.ofNat 64 svSz) (i := i) (v := lo) harrCur hi_lt
        (by simp [envGet, Val.as64, hi_eq])
        (by simp [envGet]; rfl) ?_
      d_pure
      apply wpOps_nil_erased
      let arrNext := arrCur.set i lo
      have harrNext : arrNext.length = 40 := by simp [arrNext, harrCur]
      have htailNext : ∀ j, i + 1 ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = arrSv[j]'(by omega) := by
        intro j hj1 hj2
        simp only [arrNext, List.getElem_set_ne (by omega : i ≠ j)]
        exact htail j (by omega) hj2
      have hcur_eq : arrCur[i]'(by omega) = arrSv[i]'(by omega) := htail i (by omega) hi_lt
      have hinvNext : bigVal (arrNext.take (i + 1)) + cout.toNat * 2 ^ (32 * (i + 1)) =
          bigVal (arrSv.take (i + 1)) * 10 := by
        have ht_next : arrNext.take (i + 1) = arrCur.take i ++ [lo] := by
          rw [List.take_succ_eq_append_getElem (by omega)]
          simp only [arrNext, List.take_set_of_le (Nat.le_refl i), List.getElem_set_self]
        have ht_orig : arrSv.take (i + 1) = arrSv.take i ++ [arrSv[i]'(by omega)] :=
          List.take_succ_eq_append_getElem (by omega)
        rw [ht_next, ht_orig, bigVal_append, bigVal_append,
            bigVal_cons, bigVal_cons, bigVal_nil, Nat.mul_zero, Nat.add_zero]
        simp only [List.length_take, harrCur, harrSv, Nat.min_eq_left (by omega : i ≤ 40)]
        have hpow : 2 ^ (32 * (i + 1)) = 2 ^ (32 * i) * 2 ^ 32 := by
          rw [show 32 * (i + 1) = 32 * i + 32 by omega, Nat.pow_add]
        rw [hpow, ← hcur_eq]
        exact dragon_mul10_inv_step hinv hstep_eq
      cases r with
      | zero =>
        have hi_m : i + 1 = svSz := by omega
        refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
          (by simp [envGet, Val.asBool]) rfl ?_
        d_env
        refine dragonWp_step (blkId := 116) rfl rfl ?_
        d_pure; d_pure
        apply wpOps_nil_erased
        have hinvM : bigVal (arrNext.take svSz) + cout.toNat * 2 ^ (32 * svSz) = sv * 10 := by
          rw [← hi_m, hinvNext, hi_m, htkSv]
        have hzeroM : ∀ j, svSz ≤ j → (hj : j < 40) → arrNext[j]'(by omega) = 0#32 := by
          intro j hj1 hj2
          rw [htailNext j (by omega) hj2]
          exact getElem_bigArr_zero hlSv_len hj1 hj2
        by_cases hc0 : cout = 0#64
        · refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]; exact hc0) rfl ?_
          d_env
          have hv0 : bigVal (arrNext.take svSz) = sv * 10 := by
            simp only [hc0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.add_zero] at hinvM
            exact hinvM
          exact hblk119 svSz arrNext harrNext hsvSz_pos hsvSz_le hv0 hzeroM
        · refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _
            (by simp [envGet, Val.asBool]; exact hc0) rfl ?_
          d_env
          have hfin := (dragon_mul10_raw_finish harrNext hsvSz_le hcout_lt hinvM hsv10).2 hc0
          have hlt40 : svSz < 40 := hfin.1
          refine dragonWp_step (blkId := 117) rfl rfl ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_condBr_false_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
          · simp only [envGet, List.getD_cons_zero, Val.asBool, beq_eq_false_iff_ne]
            intro heq
            have ht : (BitVec.ofNat 64 svSz).toNat = 40 := by rw [heq]; rfl
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at ht; omega
          d_env
          refine dragonWp_step (blkId := 118) rfl rfl ?_
          iterate 4 d_pure
          refine wp_store_big_limb (base := ab 0 + 16#64) (arr := arrNext)
            (sz := BitVec.ofNat 64 svSz) (i := svSz) (v := cout.truncate 32) harrNext hlt40
            (by simp only [envGet, Val.as64]
                rw [bv64_shl2_40 hsvSz_le]; rfl)
            (by simp [envGet]; rfl) ?_
          d_pure; d_pure
          apply wpOps_nil_erased
          refine wpTerm_br_eval_erased _ _ _ _ _ _ _ _ _ _ rfl ?_
          d_env
          have hm1_eq : BitVec.ofNat 64 svSz + 1#64 = BitVec.ofNat 64 (svSz + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_ofNat_add]
          rw [hm1_eq]
          exact hblk119 (svSz + 1) (arrNext.set svSz (cout.truncate 32))
            (by simp [harrNext]) (by omega) (by omega) hfin.2
            (fun j hj1 hj2 => by
              rw [List.getElem_set_ne (by omega : svSz ≠ j)]
              exact hzeroM j (by omega) hj2)
      | succ r' =>
        have hsub4 := bv64_4_succ_sub4 (r' + 1) (by omega)
        refine wpTerm_condBr_true_erased _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ rfl ?_
        · simp only [envGet, List.getD_cons_zero, Val.asBool, bne_iff_ne, ne_eq]
          exact bv64_4_ne_4 (by omega) (by omega)
        d_env
        have hstep_i : svSz - (r' + 1) = i + 1 := by omega
        have hptr_add := bv64_addr_add4 (ab 0) 16 i
        rw [hptr_add, hsub4, ← hstep_i, h10]
        exact ih (by omega) (by omega) arrNext cout harrNext hcout_lt
          (by rw [hstep_i]; exact htailNext) (by rw [hstep_i]; exact hinvNext)
  have h0_sub : svSz - svSz = 0 := Nat.sub_self svSz
  have h0_ptr : ab 0 + BitVec.ofInt 64 16 = ab 0 + 16#64 + BitVec.ofNat 64 (4 * (svSz - svSz)) := by
    rw [h0_sub]; bv_omega
  rw [h0_ptr]
  exact hloop1 svSz hsvSz_pos (Nat.le_refl _) arrSv 0#64 harrSv (by decide)
    (fun j _ _ => rfl) (by simp [h0_sub, bigVal_nil])

end VerifiedLibraries.RustStd

end
