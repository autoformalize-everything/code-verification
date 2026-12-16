/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.ScanFloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatPure
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatRoundBase
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatAfterExp
public import VerifiedLibraries.MuslRust.Proofs.Floatscan.DecfloatParse
public import VerifiedLibraries.MuslRust.Generated.MuslRustAtoms

set_option autoImplicit false
set_option maxHeartbeats 400000

/-!
# Musl `decfloat` Post-Digit Dispatch & Exponent Parsing (`+01d0..+0268`, `+0ac8..+0af8`)

Verifies the transition from the digit-parsing loop (`DecfloatParse.lean`) into
post-exponent scaling/rounding (`DecfloatAfterExp.lean`):
- `!gotdig` error exit (`+0ac8..+0adc`, `+01e0..+0200` -> `+0280`),
- Second `'.'` exit (`+0af0..+0af8` -> `+0248..+0254` -> `+0afc`),
- Non-digit/non-`'.'` exit (`+01d0..+0268`) including `scanexp` call (`+0220`),
  `LLONG_MIN` error/unget handling (`+0238..+0268`), and non-`'e'` unget (`+0af4`).
-/

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.Pure
open VerifiedLibraries.MuslRust

namespace VerifiedLibraries.MuslRust

/-! ## 1. Public Pure Result Combinator & Postcondition -/

public section

/-- Persistent code atom for `decfloat` post-digit dispatch (`+01d0..+0268`, `+0ac8..+0af8`). -/
@[expose] def decfloatPostCode (pl : LinkPlacement) : SepProp := CodeAtomLoaded decfloatAtom pl

instance instSepPersistentDecfloatPostCode (pl : LinkPlacement) :
    SepPersistent (decfloatPostCode pl) := by
  unfold decfloatPostCode; infer_instance

/-- Pure post-digit result of `decfloat`, factoring out `decfloatAfterExpVal` from `decfloatPure`. -/
@[expose] def decfloatPostRes (ops : F128Ops) (bs : List (BitVec 8)) (cIdx : Nat)
    (st : DecParseState) (bits emin sign pok : BitVec 32) : FloatscanResult :=
  let rp1 := if st.gotrad then st.rp else st.l
  if !st.gotdig then
    { retVal := 0#128, consumed := st.consumed - 1, errnoOpt := some 22#32, didResetShlim := true }
  else
    let bsAfter := bs.drop (cIdx + st.consumed)
    let (rp2, consAfter, abortShlim) :=
      if (st.c ||| 0x20#8) = 0x65#8 then
        let (eVal, eCons) := scanexpPure bsAfter pok
        if eVal = 0x8000000000000000#64 then
          if pok ≠ 0#32 then (rp1, st.consumed + eCons - 1, false)
          else (rp1, st.consumed + eCons, true)
        else
          (rp1 + eVal, st.consumed + eCons, false)
      else
        (rp1, st.consumed - 1, false)
    if abortShlim then
      { retVal := 0#128, consumed := consAfter, errnoOpt := none, didResetShlim := true }
    else
      let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
      { retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false }

/-- `decfloatPostRes` agrees on any two `ParseStateAgree` states. -/
theorem decfloatPostRes_congr (ops : F128Ops) (bs : List (BitVec 8)) (cIdx : Nat)
    {s1 s2 : DecParseState} {maxLen : Nat} (bits emin sign pok : BitVec 32)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hInv : ParseInv s1 maxLen) (hAgree : ParseStateAgree s1 s2) :
    decfloatPostRes ops bs cIdx s1 bits emin sign pok =
    decfloatPostRes ops bs cIdx s2 bits emin sign pok := by
  have ⟨_, _, _, hl, hrp, _, hgd, hgr, hc, hcons⟩ := hAgree
  unfold decfloatPostRes
  rw [← hgr, ← hrp, ← hl, ← hgd, ← hcons, ← hc]
  by_cases hgdT : s1.gotdig
  · simp only [hgdT, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases hExp : (if (s1.c ||| 0x20#8) = 0x65#8 then
        let (eVal, eCons) := scanexpPure (bs.drop (cIdx + s1.consumed)) pok
        if eVal = 0x8000000000000000#64 then
          if pok ≠ 0#32 then ((if s1.gotrad then s1.rp else s1.l), s1.consumed + eCons - 1, false)
          else ((if s1.gotrad then s1.rp else s1.l), s1.consumed + eCons, true)
        else ((if s1.gotrad then s1.rp else s1.l) + eVal, s1.consumed + eCons, false)
      else ((if s1.gotrad then s1.rp else s1.l), s1.consumed - 1, false)) with ⟨rp2, consAfter, abortShlim⟩
    dsimp only
    cases abortShlim
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hEq := decfloatAfterExpVal_congr ops bits emin sign rp2 hEmin hInv hAgree
      rw [hEq]
    · simp only [↓reduceIte]
  · simp only [hgdT, Bool.not_false, ↓reduceIte]

private theorem mk_ite_pair_post {c : Prop} [Decidable c]
    (a b : BitVec 128 × Option (BitVec 32)) (consAfter : Nat) :
    (let (rv, eo) := if c then a else b
     ({ retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false } : FloatscanResult)) =
    (if c then
       let (rv, eo) := a
       { retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false }
     else
       let (rv, eo) := b
       { retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false }) := by
  by_cases hc : c <;> simp [hc]

/-- Equivalence between `decfloatAfterExpVal` and the inlined tail of `decfloatPure`. -/
theorem decfloatAfterExp_matches_pure (ops : F128Ops) (st : DecParseState)
    (bits emin sign : BitVec 32) (rp2 : BitVec 64) (consAfter : Nat) :
    (let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
     ({ retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false } : FloatscanResult)) =
    (let x0 := st.arr.getD 0 0#32
     if x0 = 0#32 then
       { retVal := f128SignMulF64 sign 0#64, consumed := consAfter, errnoOpt := none, didResetShlim := false }
     else if st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (x0 >>> bits.toNat) = 0#32) then
       { retVal := ops.mulFn (f128OfInt32 sign) (f128OfUInt32 x0), consumed := consAfter, errnoOpt := none, didResetShlim := false }
     else
       let signF := f128OfInt32 sign
       let maxRp : Int := -(emin.toInt.tdiv 2)
       if maxRp < rp2.toInt then
         { retVal := ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax, consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
       else if rp2.toInt < emin.toInt - 226 then
         { retVal := ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin, consumed := consAfter, errnoOpt := some 34#32, didResetShlim := false }
       else
         let (arrP, kP) := decfloatPadPartial st.arr st.k st.j
         let rp32 := BitVec.truncate 32 rp2
         let minRp8 := if rp32.toInt ≤ 8 then rp32.toInt else 8
         let canSmall :=
           st.lastrp.toInt ≤ minRp8 ∧ rp2.toInt ≤ 17 ∧
           (rp32.toInt ≤ 9 ∨
             let sh := bits.toInt - 3 * (rp32.toInt - 9)
             30 < sh ∨ (arrP.getD 0 0#32 >>> sh.toNat) = 0#32)
         if canSmall then
           let x0P := arrP.getD 0 0#32
           let rv :=
             if rp2 = 9#64 then ops.mulFn (f128OfUInt32 x0P) signF
             else if rp32.toInt ≤ 8 then
               ops.divFn (ops.mulFn (f128OfUInt32 x0P) signF)
                 (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
             else
               ops.mulFn (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
                 (ops.mulFn (f128OfUInt32 x0P) signF)
           { retVal := rv, consumed := consAfter, errnoOpt := none, didResetShlim := false }
         else
           let zStrip := decfloatStripZeros arrP kP
           let (arrA, aA, zA, rpA) := decfloatAlign9 arrP zStrip rp32
           let (arrL, aL, zL, rpL, e2L) := decfloatShiftLeftFuel arrA aA zA rpA 0#32 6000
           let (arrR, aR, zR, _, e2R) := decfloatShiftRightFuel arrL aL zL rpL e2L 60000
           let (rv, eo) := decfloatRound ops arrR aR zR bits emin sign e2R
           { retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false }) := by
  unfold decfloatAfterExpVal
  change (let x0 := st.arr.getD 0 0#32
    let (rv, eo) :=
      if x0 = 0#32 then (f128SignMulF64 sign 0#64, none)
      else if st.l = rp2 ∧ st.l.toInt ≤ 9 ∧ (30 < bits.toInt ∨ (x0 >>> bits.toNat) = 0#32) then
        (ops.mulFn (f128OfInt32 sign) (f128OfUInt32 x0), none)
      else
        let signF := f128OfInt32 sign
        let maxRp : Int := -(emin.toInt.tdiv 2)
        if maxRp < rp2.toInt then
          (ops.mulFn (ops.mulFn signF f128LdblMax) f128LdblMax, some 34#32)
        else if rp2.toInt < emin.toInt - 226 then
          (ops.mulFn (ops.mulFn signF f128LdblMin) f128LdblMin, some 34#32)
        else
          let (arrP, kP) := decfloatPadPartial st.arr st.k st.j
          let rp32 := BitVec.truncate 32 rp2
          let minRp8 := if rp32.toInt ≤ 8 then rp32.toInt else 8
          let canSmall :=
            st.lastrp.toInt ≤ minRp8 ∧ rp2.toInt ≤ 17 ∧
            (rp32.toInt ≤ 9 ∨
              let sh := bits.toInt - 3 * (rp32.toInt - 9)
              30 < sh ∨ (arrP.getD 0 0#32 >>> sh.toNat) = 0#32)
          if canSmall then
            let x0P := arrP.getD 0 0#32
            let rv :=
              if rp2 = 9#64 then ops.mulFn (f128OfUInt32 x0P) signF
              else if rp32.toInt ≤ 8 then
                ops.divFn (ops.mulFn (f128OfUInt32 x0P) signF)
                  (f128OfInt32 (decfloatP10s (8 - rp32.toInt).toNat))
              else
                ops.mulFn (f128OfInt32 (decfloatP10s (rp32.toInt - 10).toNat))
                  (ops.mulFn (f128OfUInt32 x0P) signF)
            (rv, none)
          else decfloatStripAlignVal ops arrP kP bits emin sign rp2
    ({ retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false } : FloatscanResult)) = _
  rw [mk_ite_pair_post]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  rw [mk_ite_pair_post]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  rw [mk_ite_pair_post]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  rw [mk_ite_pair_post]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  cases decfloatPadPartial st.arr st.k st.j
  rw [mk_ite_pair_post]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  unfold decfloatStripAlignVal
  rfl

/-- Shared `decfloatSpec` return postcondition predicate for post-digit helpers. -/
@[expose] def dfSpecPost (f rpos shend shlim tp : BitVec 64)
    (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8)) (cIdx : Nat)
    (oldErrno : BitVec 32) (rb0 : MachineRegs) (cap : Nat)
    (PSh QSh : SepProp) (res : FloatscanResult) (pc' : BitVec 64) : SepProp :=
  ⌜pc' = rb0.x30⌝ ∗
  sepExists fun rb' =>
    ⌜CalleeSavedPreserved rb0 rb' ∧ rb'.simd.v0 = res.retVal⌝ ∗
    regsOwn rb' ∗ StackBelow rb0.sp cap ∗
    ptsTo rpos dqBuf bs ∗
    tpidrOwn .discarded tp ∗
    ptsTo (tp - 0xa4#64) .full (leBytes32 (res.errnoOpt.getD oldErrno)) ∗
    (if res.didResetShlim then QSh
     else ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + res.consumed))) ∗
       ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
       ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh)

end

/-! ## 2. Private Helpers -/

private theorem decfloatAtom_id_eq_post : (⟨"floatscan", 4⟩ : AtomId) = decfloatAtom.id := rfl
private theorem scanexpAtom_id_eq_post : (⟨"floatscan", 3⟩ : AtomId) = scanexpAtomId := rfl

private theorem slot4_uninit12_to_16_post (addr : BitVec 64) (v : BitVec 32) :
    ptsTo addr .full (leBytes32 v) ∗ ptsToUninit (addr + 4#64) 12 ⊢ |==> ptsToUninit addr 16 := by
  have h1 : ptsTo addr .full (leBytes32 v) ⊢ |==> ptsToUninit addr 4 :=
    stackFrame_ptsTo_to_uninit_len (addr := addr) (bs := leBytes32 v) (len := 4) (by simp [leBytes32])
  have h2 := ptsToUninit_split addr 4 12 (by decide)
  have h3 : addr + BitVec.ofNat 64 4 = addr + 4#64 := rfl
  rw [h3] at h2
  refine Entails.trans (sepConj_mono h1 (Entails.refl _)) ?_
  refine Entails.trans (bupd_frame_r _ _) ?_
  exact bupd_mono (Entails.of_eq h2.symm)

private theorem ptsToWords32_to_uninit8192_post (base : BitVec 64) (arr : List (BitVec 32)) (hlen : arr.length = 2048) :
    ptsToWords32 base arr ⊢ |==> ptsToUninit base 8192 := by
  have h := ptsToWords32_to_uninit (base := base) arr
  rw [hlen] at h; exact h

private theorem byte_forall_post (P : BitVec 8 → Prop) [DecidablePred P]
    (h : ∀ i : Fin 256, P (BitVec.ofNat 8 i.val)) (c : BitVec 8) : P c := by
  have h1 := h ⟨c.toNat, c.isLt⟩
  simpa [BitVec.ofNat_toNat] using h1

private theorem orr20_eq_65_iff_post (c : BitVec 8) :
    (BitVec.truncate 32 (BitVec.zeroExtend 64 c ||| 137438953504#64) ==
      BitVec.truncate 32 0x65#64) = decide ((c ||| 0x20#8) = 0x65#8) :=
  byte_forall_post (fun b =>
    (BitVec.truncate 32 (BitVec.zeroExtend 64 b ||| 137438953504#64) ==
      BitVec.truncate 32 0x65#64) = decide ((b ||| 0x20#8) = 0x65#8)) (by decide +kernel) c

private theorem zext32_bit31_false_post (c : BitVec 8) :
    (BitVec.zeroExtend 32 c).getLsbD 31 = false :=
  byte_forall_post (fun b => (BitVec.zeroExtend 32 b).getLsbD 31 = false) (by decide +kernel) c

private theorem getLsbD31_of_trunc32_zext_post {x : BitVec 64} {c : BitVec 8}
    (h : BitVec.truncate 32 x = BitVec.zeroExtend 32 c) : x.getLsbD 31 = false := by
  have h1 : (BitVec.truncate 32 x).getLsbD 31 = x.getLsbD 31 := by simp [BitVec.truncate]
  rw [← h1, h]; exact zext32_bit31_false_post c

private theorem trunc32_zext64_post (x : BitVec 32) :
    BitVec.truncate 32 (BitVec.zeroExtend 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]

private theorem calleeSavedSimd_of_eq_post {rb0 rb1 rb2 : MachineRegs} (h : CalleeSavedSimd rb0 rb1)
    (h8 : rb2.simd.v8 = rb1.simd.v8 := by rfl)
    (h9 : rb2.simd.v9 = rb1.simd.v9 := by rfl)
    (h10 : rb2.simd.v10 = rb1.simd.v10 := by rfl)
    (h11 : rb2.simd.v11 = rb1.simd.v11 := by rfl)
    (h12 : rb2.simd.v12 = rb1.simd.v12 := by rfl)
    (h13 : rb2.simd.v13 = rb1.simd.v13 := by rfl)
    (h14 : rb2.simd.v14 = rb1.simd.v14 := by rfl)
    (h15 : rb2.simd.v15 = rb1.simd.v15 := by rfl) :
    CalleeSavedSimd rb0 rb2 := by
  rcases h with ⟨s8, s9, s10, s11, s12, s13, s14, s15⟩
  exact ⟨by rw [h8]; exact s8, by rw [h9]; exact s9, by rw [h10]; exact s10, by rw [h11]; exact s11,
    by rw [h12]; exact s12, by rw [h13]; exact s13, by rw [h14]; exact s14, by rw [h15]; exact s15⟩

private theorem rpos_sub1_eq_post (rpos : BitVec 64) (a : Nat) (h : 1 ≤ a) :
    rpos + BitVec.ofNat 64 a - 1#64 = rpos + BitVec.ofNat 64 (a - 1) := by
  have : a = (a - 1) + 1 := by omega
  conv => lhs; rw [this]
  bv_omega

private theorem ptsTo_split_drop_post (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (k : Nat) (hk : k ≤ bs.length) (hbd : base.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) := by
  have hTake : (bs.take k).length = k := List.length_take_of_le hk
  have hApp := @ptsTo_append base dq (bs.take k) (bs.drop k) (by simp [hTake]; omega)
  rw [List.take_append_drop, hTake] at hApp
  exact hApp

/-! ## 3. Private Post-Digit Exit Helpers (`+0ac8`, `+0afc`, `+0248`) -/

/-- `!gotdig` error exit at `+0ac8`: unget byte, set `errno = EINVAL`, call `__shlim(f, 0)`, return `0`. -/
private theorem decfloat_no_dig_ac8_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (st : DecParseState) (bits emin sign pok oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (PSh QSh : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hshlim : shlim.msb = false)
    (hLenArr : st.arr.length = 2048) (hCons1 : 1 ≤ st.consumed) (hNotGd : st.gotdig = false)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64) (hx22E : rbE.x22 = f) (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0xac8#64)
      (CodeAtomLoaded decfloatAtom pl ∗ decfloatCode pl ∗ C.hex.ctx ∗ ctxSh ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + st.consumed))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh)
      (dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
        (decfloatPostRes ops bs cIdx st bits emin sign pok)) := by
  have h1e0 : pl.veneerAt decfloatAtom.id 0x1e0 = none := by rw [← decfloatAtom_id_eq_post]; exact hPl.1
  have h1f8 : pl.veneerAt decfloatAtom.id 0x1f8 = none := by rw [← decfloatAtom_id_eq_post]; exact hPl.2.1
  have hSpAlign : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCapSh : shStk ≤ cap - 0x20b0 := by unfold decfloatStackNeed decfloatCalleeStk at hCap; omega
  have hCapErr : (errnoLocationSpec tp).stackNeed ≤ cap - 0x20b0 := by simp [errnoLocationSpec]
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := f } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_steps 1
  sym_branch hShNeg
  · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
  · sym_steps 4
    rw [rpos_sub1_eq_post rpos (cIdx + st.consumed) (by omega)]
    sym_call (C.hex.hErrno tp)
    have hSimd1 := CalleeSavedSimd.trans_cs hSimd hcs
    clear hcs
    sym_open_inv as ⟨hErrPtr⟩
    rw [hErrPtr]
    sym_steps 5
    sym_call (hShlim (cIdx + st.consumed - 1))
    have hSimd2 := CalleeSavedSimd.trans_cs hSimd1 hcs
    clear hcs
    sym_steps 2
    sym_bupd (slot4_uninit12_to_16_post (rb0.sp - 0x2050#64) sign)
    sym_bupd (slot4_uninit12_to_16_post (rb0.sp - 0x2040#64) bits)
    sym_bupd (slot4_uninit12_to_16_post (rb0.sp - 0x2030#64) pok)
    sym_bupd (ptsToWords32_to_uninit8192_post (rb0.sp - 0x2000#64) st.arr hLenArr)
    have hPostEq : decfloatPostRes ops bs cIdx st bits emin sign pok =
        { retVal := 0#128, consumed := st.consumed - 1, errnoOpt := some 22#32, didResetShlim := true } := by
      unfold decfloatPostRes; simp only [hNotGd, Bool.not_false, ↓reduceIte]
    rw [hPostEq]
    unfold dfSpecPost; dsimp only [Option.getD]; simp only [↓reduceIte]
    sym_bind_regs rbRet
    have hRet := decfloat_ret_280_ok onExit pl rb0 rbRet 0#128 cap
      (ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 22#32) ∗ QSh)
      hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl rfl
      (calleeSavedSimd_of_eq_post hSimd2)
    unfold decfloatAddr at hRet; rw [decfloatAtom_id_eq_post] at hRet
    exact Reaches.mono_pre (by sep_frame)
      (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm)) hRet)

/-- Release `[sp+0x80]` (`pok`) and invoke `decfloat_after_exp_afc_ok`. -/
private theorem decfloat_to_afc_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (st : DecParseState) (bits emin sign pok oldErrno : BitVec 32)
    (rp2 : BitVec 64) (consAfter : Nat)
    (rb0 rbE : MachineRegs) (cap : Nat) (PSh QSh : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hBits : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hInv : ParseInv st bs.length)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw23E : BitVec.truncate 32 rbE.x23 = st.lastrp)
    (hx24E : rbE.x24 = st.l)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 st.k)
    (hw27E : BitVec.truncate 32 rbE.x27 = BitVec.ofNat 32 st.j)
    (hx28E : rbE.x28 = rp2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0xafc#64)
      (decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + consAfter))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh)
      (dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
        { retVal := rv, consumed := consAfter, errnoOpt := eo, didResetShlim := false }) := by
  sym_bupd (slot4_uninit12_to_16_post (rb0.sp - 0x2030#64) pok)
  have hAfc := decfloat_after_exp_afc_ok onExit pl hPl C tp st bs.length bits emin sign rp2 oldErrno
    rb0 rbE cap
    (ptsTo rpos dqBuf bs ∗
      ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + consAfter))) ∗
      ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
      ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh)
    hsp0 hsp_le hCap hBits hEmin hInv hspE hw19E hw23E hx24E hw25E hw27E hx28E hSimd
  unfold decfloatAddr at hAfc; rw [decfloatAtom_id_eq_post] at hAfc
  refine Reaches.mono_pre (by sep_perm) (Reaches.mono_post ?_ hAfc)
  intro pc'
  unfold dfSpecPost
  cases decfloatAfterExpVal ops st bits emin sign rp2
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm)

/-- Unget 1 byte at `+0248..+0254` and continue into `+0afc`. -/
private theorem decfloat_unget_248_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat}
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (st : DecParseState) (bits emin sign pok oldErrno : BitVec 32)
    (rp2 : BitVec 64) (totCons : Nat)
    (rb0 rbE : MachineRegs) (cap : Nat) (PSh QSh : SepProp)
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hBits : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hInv : ParseInv st bs.length) (hTot1 : 1 ≤ totCons)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hx22E : rbE.x22 = f)
    (hw23E : BitVec.truncate 32 rbE.x23 = st.lastrp)
    (hx24E : rbE.x24 = st.l)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 st.k)
    (hw27E : BitVec.truncate 32 rbE.x27 = BitVec.ofNat 32 st.j)
    (hx28E : rbE.x28 = rp2)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp2
    Reaches onExit (pl.atomAddr decfloatAtom.id + 0x248#64)
      (CodeAtomLoaded decfloatAtom pl ∗ decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗ C.hex.ctx ∗ C.ctxEx ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + totCons))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh)
      (dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
        { retVal := rv, consumed := totCons - 1, errnoOpt := eo, didResetShlim := false }) := by
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := f } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_steps 4
  rw [rpos_sub1_eq_post rpos (cIdx + totCons) (by omega), show cIdx + totCons - 1 = cIdx + (totCons - 1) by omega]
  sym_bind_regs rbAfc
  exact Reaches.mono_pre (by sep_frame)
    (decfloat_to_afc_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx st
      bits emin sign pok oldErrno rp2 (totCons - 1) rb0 rbAfc cap PSh QSh
      hsp0 hsp_le hCap hBits hEmin hInv rfl hw19E hw23E hx24E hw25E hw27E hx28E
      (calleeSavedSimd_of_eq_post hSimd))

/-! ## 4. Public Post-Digit Entry Points (`+0af0` and `+01d0`) -/

public section

/-- Second `'.'` exit from the digit loop at `+0af0`. -/
theorem decfloat_post_digit_af0_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (st : DecParseState) (bits emin sign pok oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (PSh QSh : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hBits : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hInv : ParseInv st bs.length) (hCons1 : 1 ≤ st.consumed)
    (hcDot : st.c = 0x2e#8) (hGrT : st.gotrad = true)
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hx22E : rbE.x22 = f)
    (hw23E : BitVec.truncate 32 rbE.x23 = st.lastrp)
    (hx24E : rbE.x24 = st.l)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 st.k)
    (hw26E : BitVec.truncate 32 rbE.x26 = (if st.gotdig then 1#32 else 0#32))
    (hw27E : BitVec.truncate 32 rbE.x27 = BitVec.ofNat 32 st.j)
    (hx28E : rbE.x28 = st.rp)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (decfloatAddr pl + 0xaf0#64)
      (decfloatPostCode pl ∗ decfloatCode pl ∗ decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗
        C.hex.ctx ∗ C.ctxEx ∗ ctxSh ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + st.consumed))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh)
      (dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
        (decfloatPostRes ops bs cIdx st bits emin sign pok)) := by
  unfold decfloatAddr decfloatPostCode; rw [decfloatAtom_id_eq_post]
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := f } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hspE⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_branch hGdZ
  · have hGdF : st.gotdig = false := by
      rw [hw26E] at hGdZ; cases h : st.gotdig <;> simp [h] at hGdZ; rfl
    sym_bind_regs rbN
    exact Reaches.mono_pre (by sep_frame)
      (decfloat_no_dig_ac8_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx st
        bits emin sign pok oldErrno rb0 rbN cap PSh QSh hShlim hsp0 hsp_le hCap hshlim
        hInv.hlen hCons1 hGdF rfl rfl (calleeSavedSimd_of_eq_post hSimd))
  · have hGdT : st.gotdig = true := by
      rw [hw26E] at hGdZ; cases h : st.gotdig <;> simp [h] at hGdZ; rfl
    sym_steps 1
    sym_branch hShPos
    · have hPostEq : decfloatPostRes ops bs cIdx st bits emin sign pok =
          (let (rv, eo) := decfloatAfterExpVal ops st bits emin sign st.rp
           { retVal := rv, consumed := st.consumed - 1, errnoOpt := eo, didResetShlim := false }) := by
        unfold decfloatPostRes
        have hNotE : (st.c ||| 0x20#8) ≠ 0x65#8 := by rw [hcDot]; decide
        simp only [hGrT, hGdT, hNotE, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hPostEq]
      sym_bind_regs rbU
      exact Reaches.mono_pre (by sep_frame)
        (decfloat_unget_248_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx st
          bits emin sign pok oldErrno st.rp st.consumed rb0 rbU cap PSh QSh
          hsp0 hsp_le hCap hBits hEmin hInv hCons1 rfl hw19E rfl hw23E hx24E hw25E hw27E hx28E
          (calleeSavedSimd_of_eq_post hSimd))
    · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShPos; cases hShPos

/-- Non-digit/non-`'.'` exit from the digit loop at `+01d0..+0268`. -/
theorem decfloat_post_digit_1d0_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    {ops : F128Ops} {addStk subStk mulStk divStk fmodStk shStk : Nat} {ctxSh : SepProp} [SepPersistent ctxSh]
    (hPl : DecfloatPlacement pl) (C : DecfloatCallees onExit pl ops addStk subStk mulStk divStk fmodStk)
    (f rpos shend shlim tp : BitVec 64) (dqBuf dqShend dqShlim : Dfrac) (bs : List (BitVec 8))
    (cIdx : Nat) (st : DecParseState) (bits emin sign pok oldErrno : BitVec 32)
    (rb0 rbE : MachineRegs) (cap : Nat) (PSh QSh : SepProp)
    (hShlim : ∀ idx, AbiCallOk onExit (pl.symAddr "__shlim") ctxSh
      { stackNeed := shStk,
        pre := fun rb => ⌜rb.x0 = f ∧ rb.x1 = 0#64⌝ ∗
          ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 idx)) ∗
          ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
          ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗ PSh,
        post := fun _ _ => QSh })
    (hsp0 : rb0.sp.toNat % 16 = 0) (hsp_le : 0x20b0 ≤ rb0.sp.toNat)
    (hCap : decfloatStackNeed addStk subStk mulStk divStk fmodStk shStk ≤ cap)
    (hBits : 24 ≤ bits.toInt ∧ bits.toInt ≤ 113)
    (hEmin : -17000 ≤ emin.toInt ∧ emin.toInt ≤ 0)
    (hshlim : shlim.msb = false)
    (hbd : rpos.toNat + bs.length ≤ 2 ^ 64)
    (hNoShend : ∀ i < bs.length, rpos + BitVec.ofNat 64 i ≠ shend)
    (hInv : ParseInv st bs.length) (hCons1 : 1 ≤ st.consumed)
    (hLe : cIdx + st.consumed ≤ bs.length)
    (hZ : st.c ≠ 0#8 → 0#8 ∈ bs.drop (cIdx + st.consumed))
    (hspE : rbE.sp = rb0.sp - 0x20b0#64)
    (hw0E : BitVec.truncate 32 rbE.x0 = BitVec.zeroExtend 32 st.c)
    (hw19E : BitVec.truncate 32 rbE.x19 = emin)
    (hw20E : BitVec.truncate 32 rbE.x20 = (if st.gotrad then 1#32 else 0#32))
    (hx22E : rbE.x22 = f)
    (hw23E : BitVec.truncate 32 rbE.x23 = st.lastrp)
    (hx24E : rbE.x24 = st.l)
    (hw25E : BitVec.truncate 32 rbE.x25 = BitVec.ofNat 32 st.k)
    (hw26E : BitVec.truncate 32 rbE.x26 = (if st.gotdig then 1#32 else 0#32))
    (hw27E : BitVec.truncate 32 rbE.x27 = BitVec.ofNat 32 st.j)
    (hx28E : rbE.x28 = st.rp)
    (hSimd : CalleeSavedSimd rb0 rbE) :
    Reaches onExit (decfloatAddr pl + 0x1d0#64)
      (decfloatPostCode pl ∗ decfloatCode pl ∗ decfloatAfterExpCode pl ∗ decfloatRoundRodata pl ∗
        C.hex.ctx ∗ C.ctxEx ∗ ctxSh ∗
        regsOwn rbE ∗ StackBelow (rb0.sp - 0x20b0#64) (cap - 0x20b0) ∗
        DecfloatSavedRegs rb0.sp rb0 ∗
        ptsTo (rb0.sp - 0x2050#64) .full (leBytes32 sign) ∗ ptsToUninit (rb0.sp - 0x204c#64) 12 ∗
        ptsTo (rb0.sp - 0x2040#64) .full (leBytes32 bits) ∗ ptsToUninit (rb0.sp - 0x203c#64) 12 ∗
        ptsTo (rb0.sp - 0x2030#64) .full (leBytes32 pok) ∗ ptsToUninit (rb0.sp - 0x202c#64) 12 ∗
        ptsToUninit (rb0.sp - 0x2020#64) 16 ∗ ptsToUninit (rb0.sp - 0x2010#64) 16 ∗
        ptsToWords32 (rb0.sp - 0x2000#64) st.arr ∗
        ptsTo (f + 0x08#64) .full (leBytes64 (rpos + BitVec.ofNat 64 (cIdx + st.consumed))) ∗
        ptsTo (f + 0xb8#64) dqShend (leBytes64 shend) ∗
        ptsTo (f + 0xc0#64) dqShlim (leBytes64 shlim) ∗
        ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
        ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ PSh)
      (dfSpecPost f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx oldErrno rb0 cap PSh QSh
        (decfloatPostRes ops bs cIdx st bits emin sign pok)) := by
  unfold decfloatAddr decfloatPostCode; rw [decfloatAtom_id_eq_post]
  have h220 : pl.veneerAt decfloatAtom.id 0x220 = none := by rw [← decfloatAtom_id_eq_post]; exact hPl.2.2.1
  have h260 : pl.veneerAt decfloatAtom.id 0x260 = none := by rw [← decfloatAtom_id_eq_post]; exact hPl.2.2.2.1
  have hSpAlign : (rb0.sp - 0x20b0#64).toNat % 16 = 0 := sp_sub_20b0_align16 rb0.sp hsp0
  have hCapSh : shStk ≤ cap - 0x20b0 := by unfold decfloatStackNeed decfloatCalleeStk at hCap; omega
  have hCapExp : 48 ≤ cap - 0x20b0 := by unfold decfloatStackNeed decfloatCalleeStk at hCap; omega
  have hrbE : rbE = { rbE with sp := rb0.sp - 0x20b0#64, x22 := f, x24 := st.l, x28 := st.rp } := by
    cases rbE; simp only [MachineRegs.mk.injEq, true_and, and_true]; exact ⟨hx22E, hx24E, hx28E, hspE⟩
  sep_apply (Entails.of_eq (congrArg regsOwn hrbE))
  sym_steps 2
  have hrp1Eq : (if (BitVec.truncate 32 rbE.x20 != BitVec.truncate 32 0#64) = true then st.rp else st.l) =
      (if st.gotrad then st.rp else st.l) := by
    rw [hw20E]; cases st.gotrad <;> simp
  rw [hrp1Eq]
  let rp1 : BitVec 64 := if st.gotrad then st.rp else st.l
  sym_branch hGdNz
  · have hGdT : st.gotdig = true := by
      rw [hw26E] at hGdNz; cases h : st.gotdig <;> simp [h] at hGdNz; rfl
    sym_steps 2
    rw [hw0E]
    sym_branch hEqE
    · rw [orr20_eq_65_iff_post] at hEqE
      have hcE : (st.c ||| 0x20#8) = 0x65#8 := of_decide_eq_true hEqE
      have hcNe0 : st.c ≠ 0#8 := by intro h0; rw [h0] at hcE; exact absurd hcE (by decide)
      have hStop : ScanexpHasStop (bs.drop (cIdx + st.consumed)) :=
        scanexpHasStop_of_mem_zero _ (hZ hcNe0)
      sym_steps 2
      have hSplitBuf := ptsTo_split_drop_post rpos dqBuf bs (cIdx + st.consumed) hLe hbd
      sep_apply (Entails.of_eq hSplitBuf)
      have hRposBd : (rpos + BitVec.ofNat 64 (cIdx + st.consumed)).toNat +
          (bs.drop (cIdx + st.consumed)).length ≤ 2 ^ 64 := by
        simp only [List.length_drop]; bv_omega
      have hNoShendDrop : ∀ i < (bs.drop (cIdx + st.consumed)).length,
          rpos + BitVec.ofNat 64 (cIdx + st.consumed + i) ≠ shend := by
        intro i hi
        simp only [List.length_drop] at hi
        exact hNoShend (cIdx + st.consumed + i) (by omega)
      have hScanCall := C.hex.hScanexp f (rpos + BitVec.ofNat 64 (cIdx + st.consumed)) shend shlim
        pok dqBuf dqShend dqShlim (bs.drop (cIdx + st.consumed))
      unfold floatscanScanexpAddr at hScanCall
      rw [scanexpAtom_id_eq_post] at hScanCall
      sym_call hScanCall
      have hSimdSc := CalleeSavedSimd.trans_cs hSimd hcs
      clear hcs
      sym_open_inv as ⟨hExpRet⟩
      sep_apply (Entails.of_eq hSplitBuf.symm)
      rcases hScEq : scanexpPure (bs.drop (cIdx + st.consumed)) pok with ⟨eVal, eCons⟩
      rw [hScEq] at hExpRet
      dsimp only at hExpRet
      rw [hExpRet]
      dsimp only
      rw [Nat.add_assoc cIdx st.consumed eCons]
      sym_steps 2
      sym_branch hEqMin
      · have heMin : eVal = 0x8000000000000000#64 := by simpa using hEqMin
        sym_steps 1
        sym_branch hPokZ
        · have hPok0 : pok = 0#32 := by simpa [trunc32_zext64_post] using hPokZ
          sym_steps 2
          sym_call (hShlim (cIdx + (st.consumed + eCons)))
          have hSimdSh := CalleeSavedSimd.trans_cs hSimdSc hcs
          clear hcs
          sym_steps 2
          sym_bupd (slot4_uninit12_to_16_post (rb0.sp - 0x2050#64) sign)
          sym_bupd (slot4_uninit12_to_16_post (rb0.sp - 0x2040#64) bits)
          sym_bupd (slot4_uninit12_to_16_post (rb0.sp - 0x2030#64) pok)
          sym_bupd (ptsToWords32_to_uninit8192_post (rb0.sp - 0x2000#64) st.arr hInv.hlen)
          have hPostEq : decfloatPostRes ops bs cIdx st bits emin sign pok =
              { retVal := 0#128, consumed := st.consumed + eCons, errnoOpt := none, didResetShlim := true } := by
            unfold decfloatPostRes
            simp only [hGdT, hcE, hScEq, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            simp only [heMin, hPok0, ne_eq, not_true_eq_false, ↓reduceIte]
          rw [hPostEq]
          unfold dfSpecPost; dsimp only [Option.getD]; simp only [↓reduceIte]
          sym_bind_regs rbRet
          have hRet := decfloat_ret_280_ok onExit pl rb0 rbRet 0#128 cap
            (ptsTo rpos dqBuf bs ∗ tpidrOwn .discarded tp ∗
              ptsTo (tp - 0xa4#64) .full (leBytes32 oldErrno) ∗ QSh)
            hsp0 hsp_le (by unfold decfloatStackNeed at hCap; omega) rfl rfl
            (calleeSavedSimd_of_eq_post hSimdSh)
          unfold decfloatAddr at hRet; rw [decfloatAtom_id_eq_post] at hRet
          exact Reaches.mono_pre (by sep_frame)
            (Reaches.mono_post (fun _ => sepConj_mono (Entails.refl _) (sepExists_mono fun _ => by sep_perm)) hRet)
        · have hPokNe : pok ≠ 0#32 := by simpa [trunc32_zext64_post] using hPokZ
          sym_steps 1
          sym_branch hShNeg
          · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShNeg; cases hShNeg
          · have hPostEq : decfloatPostRes ops bs cIdx st bits emin sign pok =
                (let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp1
                 { retVal := rv, consumed := st.consumed + eCons - 1, errnoOpt := eo, didResetShlim := false }) := by
              unfold decfloatPostRes
              simp only [hGdT, hcE, hScEq, heMin, hPokNe, ne_eq, not_false_eq_true,
                Bool.not_true, Bool.false_eq_true, ↓reduceIte, rp1]
            rw [hPostEq]
            sym_bind_regs rbU
            exact Reaches.mono_pre (by sep_frame)
              (decfloat_unget_248_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx st
                bits emin sign pok oldErrno rp1 (st.consumed + eCons) rb0 rbU cap PSh QSh
                hsp0 hsp_le hCap hBits hEmin hInv (by omega) rfl hw19E rfl hw23E rfl hw25E hw27E rfl
                (calleeSavedSimd_of_eq_post hSimdSc))
      · have heNeMin : eVal ≠ 0x8000000000000000#64 := by simpa using hEqMin
        sym_steps 2
        have hPostEq : decfloatPostRes ops bs cIdx st bits emin sign pok =
            (let (rv, eo) := decfloatAfterExpVal ops st bits emin sign (rp1 + eVal)
             { retVal := rv, consumed := st.consumed + eCons, errnoOpt := eo, didResetShlim := false }) := by
          unfold decfloatPostRes
          simp only [hGdT, hcE, hScEq, heNeMin, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rp1]
        rw [hPostEq]
        sym_bind_regs rbAfc
        exact Reaches.mono_pre (by sep_frame)
          (decfloat_to_afc_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx st
            bits emin sign pok oldErrno (rp1 + eVal) (st.consumed + eCons) rb0 rbAfc cap PSh QSh
            hsp0 hsp_le hCap hBits hEmin hInv rfl hw19E hw23E rfl hw25E hw27E rfl
            (calleeSavedSimd_of_eq_post hSimdSc))
    · rw [orr20_eq_65_iff_post] at hEqE
      have hcNeE : (st.c ||| 0x20#8) ≠ 0x65#8 := of_decide_eq_false hEqE
      sym_branch hNeg
      · exfalso; rw [getLsbD31_of_trunc32_zext_post hw0E] at hNeg; cases hNeg
      · sym_steps 2
        sym_branch hShPos
        · have hPostEq : decfloatPostRes ops bs cIdx st bits emin sign pok =
              (let (rv, eo) := decfloatAfterExpVal ops st bits emin sign rp1
               { retVal := rv, consumed := st.consumed - 1, errnoOpt := eo, didResetShlim := false }) := by
            unfold decfloatPostRes
            simp only [hGdT, hcNeE, Bool.not_true, Bool.false_eq_true, ↓reduceIte, rp1]
          rw [hPostEq]
          sym_bind_regs rbU
          exact Reaches.mono_pre (by sep_frame)
            (decfloat_unget_248_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx st
              bits emin sign pok oldErrno rp1 st.consumed rb0 rbU cap PSh QSh
              hsp0 hsp_le hCap hBits hEmin hInv hCons1 rfl hw19E rfl hw23E rfl hw25E hw27E rfl
              (calleeSavedSimd_of_eq_post hSimd))
        · exfalso; rw [← BitVec.msb_eq_getLsbD_last, hshlim] at hShPos; cases hShPos
  · have hGdF : st.gotdig = false := by
      rw [hw26E] at hGdNz; cases h : st.gotdig <;> simp [h] at hGdNz; rfl
    sym_branch hPos
    · sym_bind_regs rbN
      exact Reaches.mono_pre (by sep_frame)
        (decfloat_no_dig_ac8_ok onExit pl hPl C f rpos shend shlim tp dqBuf dqShend dqShlim bs cIdx st
          bits emin sign pok oldErrno rb0 rbN cap PSh QSh hShlim hsp0 hsp_le hCap hshlim
          hInv.hlen hCons1 hGdF rfl rfl (calleeSavedSimd_of_eq_post hSimd))
    · exfalso; rw [getLsbD31_of_trunc32_zext_post hw0E] at hPos; cases hPos

end

end VerifiedLibraries.MuslRust
