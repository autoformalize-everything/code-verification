/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.SpqrV1.Prost.MessageMerge.Append -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeStep -- proof-setup: allow-public-import

/-!
# Shared BitVec, Scratch-Join, & `LoopBudget` Step Helpers (`ProtoMergeFrame`)

BitVec comparison lemmas, stack scratch joining helpers, `LoopBudget` / `mergeMessageBin` step
lemmas, and empty `SpqrByteVecOwn` / niche helpers for SPQR `message::merge` proofs in
`LibsignalBinary`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.ProtoMergeFrame

open Arm64
open AtomSep (
  SepProp Entails ptsTo ptsToU64 ptsToUninit
  sepExists_intro sepExists_elim pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append length_leBytes64
)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType DecodeErr decodeVarint decodeKey mergeMessage
)
open CryptoVerification.SpqrV1.Prost.MessageMerge (
  ProtoPrefixStep decodeKey_length_lt mergeLoopBin mergeMessageBin mergeLoopBin_fuel
)
open LibsignalBinary.Proofs.Spqr.Defs (SpqrByteVecOwn)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (ProstDecodeErrOwn)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (mergePhysNeed mergeSlotsNeed)
open LibsignalBinary.Proofs.Spqr.ProtoMergeStep (
  LoopBudget loopBudget_exit_ok loopBudget_err_direct loopBudget_step_ok loopBudget_step_err
  mergeMessage_of_bin_none mergeMessage_of_bin_some
)

/-! ## 1. BitVec Branch Conditions & Stack Scratch Joining -/

theorem subs_hs_iff_le {n : Nat} {len : BitVec 64} (hn : n < 2 ^ 64) :
    (len ≤ BitVec.ofNat 64 n) ↔ len.toNat ≤ n := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem ofNat_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) ↔ a ≤ b := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a < BitVec.ofNat 64 b) ↔ a < b := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a = BitVec.ofNat 64 b) ↔ a = b :=
  ⟨fun h => by
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this,
   fun h => h ▸ rfl⟩

theorem wt_not_lt6 {x : BitVec 64} (h : 6#64 ≤ x) : ¬ x.toNat < 6 := by
  rw [BitVec.le_def] at h; change 6 ≤ x.toNat at h; omega

theorem wt_lt6 {x : BitVec 64} (h : ¬ 6#64 ≤ x) : x.toNat < 6 := by
  rw [BitVec.le_def] at h; change ¬ 6 ≤ x.toNat at h; omega

theorem w_lsr3_eq (k : BitVec 64) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 k) >>> 3) = (k.truncate 32) >>> 3 := by
  bv_omega

theorem err_ptr_ne_zero {block : BitVec 64 → Nat → SepProp} {errPtr : BitVec 64} {k : Nat} :
    ProstDecodeErrOwn block errPtr k ⊢ ⌜errPtr ≠ 0#64⌝ ∗ ProstDecodeErrOwn block errPtr k := by
  unfold ProstDecodeErrOwn
  apply sepExists_elim; intro kb; apply sepExists_elim; intro sc; apply sepExists_elim; intro es
  apply pure_sepConj_elim_left; intro hp
  refine pure_sepConj_intro_left hp.1 ?_
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ sc)
  refine Entails.trans ?_ (sepExists_intro _ es)
  exact pure_sepConj_intro_left hp Entails.rfl

theorem join_pts_8_8 (p : BitVec 64) (w0 w1 : BitVec 64) (_hb : p.toNat + 16 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1)) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) := by
  have h := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w0) (bs2 := leBytes64 w1)
    (by rw [length_leBytes64, length_leBytes64]; decide)).symm
  rw [length_leBytes64] at h; exact h

theorem join_pts_8_1_1 (p : BitVec 64) (w : BitVec 64) (b0 b1 : BitVec 8)
    (_hb : p.toNat + 10 ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1]) =
      ptsTo p .full (leBytes64 w ++ [b0, b1]) := by
  have h1 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1]) (by simp)).symm
  have h9 : (p + 8#64) + BitVec.ofNat 64 ([b0] : List (BitVec 8)).length = p + 9#64 := by
    simp [BitVec.add_assoc]
  have h2 := (ptsTo_append (addr := p) (dq := .full)
    (bs1 := leBytes64 w) (bs2 := [b0, b1]) (by rw [length_leBytes64]; simp)).symm
  rw [h9] at h1; rw [length_leBytes64] at h2; rw [h1]; exact h2

theorem uninit_8_eq (p w : BitVec 64) :
    ptsToUninit (p + 8#64) 40 =
      ptsToUninit (p + BitVec.ofNat 64 (leBytes64 w).length) (48 - (leBytes64 w).length) := by
  rw [length_leBytes64]

theorem uninit_8_8_eq (p w0 w1 : BitVec 64) :
    ptsToUninit (p + 8#64 + 8#64) 32 =
      ptsToUninit (p + BitVec.ofNat 64 (leBytes64 w0 ++ leBytes64 w1).length)
        (48 - (leBytes64 w0 ++ leBytes64 w1).length) := by
  rw [List.length_append, length_leBytes64, length_leBytes64, BitVec.add_assoc]; rfl

theorem uninit_9_1_eq (p w : BitVec 64) (b0 b1 : BitVec 8) :
    ptsToUninit (p + 9#64 + 1#64) 38 =
      ptsToUninit (p + BitVec.ofNat 64 (leBytes64 w ++ [b0, b1]).length)
        (48 - (leBytes64 w ++ [b0, b1]).length) := by
  simp only [List.length_append, List.length_cons, List.length_nil,
    length_leBytes64, BitVec.add_assoc]; rfl

/-! ## 2. Compact 1-Line `LoopBudget` & `mergeMessage` Step Lemmas -/

theorem loopBudget_has_step {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {C E k physAvail limit depth depth' curPhys : Nat} {m0 curM : M} {bs0 cur : List (BitVec 8)}
    (hgt : limit < cur.length)
    (hb : LoopBudget mf C E k physAvail m0 bs0 depth curM cur limit depth' curPhys) :
    C ≤ curPhys := by
  unfold LoopBudget at hb
  rcases hloop : mergeLoopBin mf (cur.length - limit) curM cur limit depth' with _ | _ <;>
    rw [hloop] at hb
  · have := Nat.mul_le_mul_left C (show 1 ≤ cur.length by omega); omega
  · have := Nat.mul_le_mul_left C (show 1 ≤ cur.length - limit by omega); omega

theorem mergeMessageBin_of_loop {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    {m0 : M} {bs0 rest0 : List (BitVec 8)} {len : BitVec 64} {depth' : Nat}
    (hdv : decodeVarint bs0 = .ok (len, rest0)) (hle : len.toNat ≤ rest0.length) :
    mergeMessageBin mf .lengthDelimited m0 bs0 depth' =
      (mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0
        (rest0.length - len.toNat) depth').map (fun m' => (m', rest0.drop len.toNat)) := by
  unfold mergeMessageBin
  have hnot_lt : ¬ (rest0.length < len.toNat) := by omega
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdv, Except.toOption, hnot_lt]
  rcases mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0
    (rest0.length - len.toNat) depth' with _ | _ <;> rfl

theorem loop_err_of_eof {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hle_lim : cur.length ≤ rest0.length - len.toNat) (hne_lim : cur.length ≠ rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      Ep ≤ curPhys ∧ pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth ≤ curPhys - Ep ∧
      Es ≤ curSlots ∧ sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth ≤ curSlots - Es := by
  subst hd
  have hnone_cur :
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [mergeLoopBin.eq_def]; simp [hle_lim, hne_lim]
  have hnone_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = none := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl
  obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none hmf hnone_bin
  have ⟨hep, hpa⟩ := loopBudget_err_direct hnone_cur hbp
  have ⟨hes, hsa⟩ := loopBudget_err_direct hnone_cur hbs
  exact ⟨e, hmm, hep, hpa, hes, hsa⟩

theorem loop_exit_ok {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (heq_lim : cur.length = rest0.length - len.toNat)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mergeMessage mf .lengthDelimited m0 bs0 depth = .ok (curM, rest0.drop len.toNat) ∧
      pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth ≤ curPhys ∧
      sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth ≤ curSlots := by
  subst hd
  have hsome_cur :
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = some curM := by
    rw [mergeLoopBin.eq_def]; simp [heq_lim]
  have hsome_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = some (curM, rest0.drop len.toNat) := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hsome_cur]; rfl
  exact ⟨mergeMessage_of_bin_some hmf hsome_bin, loopBudget_exit_ok heq_lim hbp, loopBudget_exit_ok heq_lim hbs⟩

theorem loop_err_of_dk {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur : List (BitVec 8)} {len : BitVec 64}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk_err : (decodeKey cur).toOption = none)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      Ep ≤ curPhys ∧ pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth ≤ curPhys - Ep ∧
      Es ≤ curSlots ∧ sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth ≤ curSlots - Es := by
  subst hd
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 :=
    ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hnone_cur :
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [hf', mergeLoopBin.eq_def]; simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk_err]
  have hnone_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = none := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl
  obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none hmf hnone_bin
  have ⟨hep, hpa⟩ := loopBudget_err_direct hnone_cur hbp
  have ⟨hes, hsa⟩ := loopBudget_err_direct hnone_cur hbs
  exact ⟨e, hmm, hep, hpa, hes, hsa⟩

theorem loop_err_of_field {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots depth depth' : Nat}
    {m0 curM : M} {bs0 rest0 cur rest : List (BitVec 8)} {len : BitVec 64}
    {tag : BitVec 32} {wt_f : WireType} {ef : DecodeErr}
    (hdv0 : decodeVarint bs0 = .ok (len, rest0)) (hlen_le : len.toNat ≤ rest0.length)
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (herr_f : mf curM tag wt_f rest depth' = .error ef)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    ∃ e, mergeMessage mf .lengthDelimited m0 bs0 depth = .error e ∧
      pa - mergePhysNeed mf Cp Ep k .lengthDelimited m0 bs0 depth + Cp * rest.length + Cp + (k + 1) * Ep ≤ curPhys ∧
      sa - mergeSlotsNeed mf Cs Es k .lengthDelimited m0 bs0 depth + Cs * rest.length + Cs + (k + 1) * Es ≤ curSlots := by
  subst hd
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 :=
    ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hnone_cur :
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' = none := by
    rw [hf', mergeLoopBin.eq_def]
    simp [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, hdk, herr_f, Except.toOption]
  have hnone_bin : mergeMessageBin mf .lengthDelimited m0 bs0 depth' = none := by
    rw [mergeMessageBin_of_loop hdv0 hlen_le, hloop_eq, hnone_cur]; rfl
  obtain ⟨e, hmm⟩ := mergeMessage_of_bin_none hmf hnone_bin
  exact ⟨e, hmm, loopBudget_step_err hgt hdk herr_f hbp, loopBudget_step_err hgt hdk herr_f hbs⟩

theorem loop_ok_of_field {M : Type}
    {mf : M → BitVec 32 → WireType → List (BitVec 8) → Nat → Except DecodeErr (M × List (BitVec 8))}
    (hmf : ∀ m tag wt d, ProtoPrefixStep (fun bs => mf m tag wt bs d))
    {Cp Ep Cs Es k pa sa curPhys curSlots nextPhys nextSlots costP costS depth depth' : Nat}
    {m0 curM nextM : M} {bs0 rest0 cur rest rest' : List (BitVec 8)}
    {len : BitVec 64} {tag : BitVec 32} {wt_f : WireType}
    (hgt : rest0.length - len.toNat < cur.length) (hdk : decodeKey cur = .ok ((tag, wt_f), rest))
    (hok_f : mf curM tag wt_f rest depth' = .ok (nextM, rest'))
    (hcostP : costP ≤ Cp * (cur.length - rest'.length)) (hafterP : curPhys - costP ≤ nextPhys)
    (hcostS : costS ≤ Cs * (cur.length - rest'.length)) (hafterS : curSlots - costS ≤ nextSlots)
    (hloop_eq : mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth')
    (hbp : LoopBudget mf Cp Ep k pa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curPhys)
    (hbs : LoopBudget mf Cs Es k sa m0 bs0 depth curM cur (rest0.length - len.toNat) depth' curSlots)
    (hd : depth = depth' + 1 := by rfl) :
    mergeLoopBin mf (rest0.length - (rest0.length - len.toNat)) m0 rest0 (rest0.length - len.toNat) depth' =
      mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' ∧
      LoopBudget mf Cp Ep k pa m0 bs0 depth nextM rest' (rest0.length - len.toNat) depth' nextPhys ∧
      LoopBudget mf Cs Es k sa m0 bs0 depth nextM rest' (rest0.length - len.toNat) depth' nextSlots := by
  subst hd
  have hlt1 := decodeKey_length_lt hdk
  have hle2 := (hmf curM tag wt_f depth').length_le hok_f
  obtain ⟨f', hf'⟩ : ∃ f', cur.length - (rest0.length - len.toNat) = f' + 1 :=
    ⟨cur.length - (rest0.length - len.toNat) - 1, by omega⟩
  have hstep :
      mergeLoopBin mf (cur.length - (rest0.length - len.toNat)) curM cur (rest0.length - len.toNat) depth' =
        mergeLoopBin mf (rest'.length - (rest0.length - len.toNat)) nextM rest' (rest0.length - len.toNat) depth' := by
    rw [hf', mergeLoopBin.eq_def]
    simp only [show ¬ (cur.length ≤ rest0.length - len.toNat) by omega, ↓reduceIte, hdk, hok_f, Except.toOption]
    exact mergeLoopBin_fuel hmf _ rest' _ f' _ nextM depth' (Nat.le_refl _) (by omega) (Nat.le_refl _)
  exact ⟨hloop_eq.trans hstep, loopBudget_step_ok hmf hgt hdk hok_f hcostP hafterP hbp,
    loopBudget_step_ok hmf hgt hdk hok_f hcostS hafterS hbs⟩

/-! ## 3. `SpqrByteVecOwn` Empty Initializer & Niche Helpers -/

theorem spqrByteVecOwn_empty_of_hdr (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (hb : ptr.toNat + 24 ≤ 2 ^ 64) :
    (ptsToU64 ptr .full 0#64 ∗ ptsToU64 (ptr + 8#64) .full 1#64 ∗ ptsToU64 (ptr + 16#64) .full 0#64) ⊢
      SpqrByteVecOwn block ptr .full [] := by
  unfold SpqrByteVecOwn
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ 1#64)
  exact pure_sepConj_intro_left ⟨hb, by decide, by decide, by decide, by simp⟩ (by simp; exact Entails.rfl)

theorem cap_add_one_ne_zero {cap : Nat} (hcap : cap < 2 ^ 63) :
    BitVec.ofNat 64 cap + 1#64 ≠ 0#64 := by
  intro heq; have h := congrArg BitVec.toNat heq
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, h1, h0,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

end LibsignalBinary.Proofs.Spqr.ProtoMergeFrame
