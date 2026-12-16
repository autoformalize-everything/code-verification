/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Musl.Proofs.Interfaces
import ProofLib.Arm64.V4.Upper
import ProofLib.Core.V4.Tactics
import VerifiedLibraries.Musl.Generated.MemcpyV4
import VerifiedLibraries.Musl.Proofs.ShallowHelpers

/-!
# Musl `memcpy` Proof (`VerifiedLibraries.Musl.Proofs.Memcpy`)

Verifies `memcpyAtom` across all five size paths (`n = 0`, `1 ≤ n ≤ 3`, `4 ≤ n ≤ 15`,
`16 ≤ n ≤ 63`, and `n ≥ 64` aligned 16-byte SIMD loop) against `memcpySpec` and
`memcpyUninitSpec` (for arbitrary `dq : Dfrac`) using ProofLib V4's shallow layer
(`Origins` / `MemState.ofMutImmut`, `wpOps_load_world_erased`, `wpOps_store_world_erased`,
`v4_origin_rw`, `Shallow.RegionLiftTerm` `regionLiftTerm_loop` / `regionLiftTerm_seq`, and
`wp_erased_*`) over the out-of-source generated `NoTpidr` certificate (`Generated/MemcpyV4`),
and registers `@[fn_spec "memcpy"]` contracts.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Musl

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink AtomSep.ABI.V2
open ProofLib.V4 ProofLib.V4.Shallow ProofLib.V4.Tactics ProofLib.Arm64.V4 ProofLib.Arm64.V4.Bridges
open VerifiedLibraries.Musl.Generated.MemcpyV4
open VerifiedLibraries.Musl.Proofs

/-! ## 1. Pure Slice-Overwrite & Bitvector Arithmetic Helpers -/

private theorem spliceBytes_copy_prefix {curBs srcBs : Bytes} {k off w : Nat}
    (hlen : curBs.length = srcBs.length)
    (hpref : curBs.take k = srcBs.take k)
    (hk_le : k ≤ srcBs.length) (hoff_le : off ≤ k) (hbnd : off + w ≤ srcBs.length) :
    (spliceBytes curBs off w ((srcBs.drop off).take w)).take (max k (off + w)) =
      srcBs.take (max k (off + w)) := by
  have hrl : ((srcBs.drop off).take w).length = w := by simp; omega
  have hlen' : (spliceBytes curBs off w ((srcBs.drop off).take w)).length = srcBs.length := by
    rw [spliceBytes_length hrl (by omega), hlen]
  have hmax_le : max k (off + w) ≤ srcBs.length := by omega
  apply List.ext_getElem
  · simp [hlen', hmax_le]
  · intro i hi1 hi2
    have hi : i < max k (off + w) := by simp [hmax_le] at hi2; exact hi2
    have hcur_eq : ∀ j (hj : j < k), curBs[j]'(by omega) = srcBs[j]'(by omega) := fun j hj => by
      have h := congrArg (fun l => l[j]?) hpref
      simp [List.getElem?_take_of_lt hj, List.getElem?_eq_getElem (by omega : j < curBs.length),
            List.getElem?_eq_getElem (by omega : j < srcBs.length)] at h
      exact h
    have htlen : (curBs.take off).length = off := by simp [hlen]; omega
    simp only [List.getElem_take, spliceBytes]
    by_cases h1 : i < off
    · rw [List.getElem_append_left (by simp [htlen]; omega),
          List.getElem_append_left (by omega), List.getElem_take]
      exact hcur_eq i (by omega)
    · by_cases h2 : i < off + w
      · rw [List.getElem_append_left (by simp [htlen, hrl]; omega),
            List.getElem_append_right (by omega)]
        simp only [htlen, List.getElem_take, List.getElem_drop]; congr 1; omega
      · rw [List.getElem_append_right (by simp [htlen, hrl]; omega)]
        simp only [List.length_append, htlen, hrl, List.getElem_drop]
        have hidx : off + w + (i - (off + w)) = i := by omega
        simp only [hidx]; exact hcur_eq i (by omega)

private theorem eq_of_take_length {curBs srcBs : Bytes}
    (hlen : curBs.length = srcBs.length)
    (hpref : curBs.take srcBs.length = srcBs.take srcBs.length) :
    curBs = srcBs := by
  have h1 : curBs.take srcBs.length = curBs := by rw [← hlen, List.take_length]
  rw [h1, List.take_length] at hpref; exact hpref

private theorem bv64_eq_ofNat_toNat (x : BitVec 64) : x = BitVec.ofNat 64 x.toNat := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bv64_ofNat_sub {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  conv => lhs; arg 1; rw [(Nat.sub_add_cancel hle).symm]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

private theorem bv64_ult_const_true {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat) (h : (BitVec.ofNat 64 c).ult x = true) :
    c + 1 ≤ len := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, decide_eq_true_eq] at h; omega

private theorem bv64_ult_const_false {c : Nat} {x : BitVec 64} {len : Nat}
    (hc : c < 2 ^ 64) (hlen : len = x.toNat) (h : (BitVec.ofNat 64 c).ult x = false) :
    len ≤ c := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, decide_eq_false_iff_not] at h; omega

private theorem bv64_and_15_lt (x : BitVec 64) : (x &&& 15#64).toNat < 16 := by
  rw [BitVec.toNat_and]
  change x.toNat &&& (2 ^ 4 - 1) < 16
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt x.toNat (by decide)

private theorem bv64_ofNat_lsr4 {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> 4 = BitVec.ofNat 64 (a / 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self a _) ha)]

private theorem offsets_1_3_fin :
    ∀ k : Fin 4, 1 ≤ k.val →
      let n := k.val; let off1 := (BitVec.ofNat 64 n >>> 1).toNat; let off2 := n - 1
      off1 + 1 ≤ n ∧ off2 + 1 ≤ n ∧ off1 ≤ 1 ∧ off2 ≤ max 1 (off1 + 1) ∧
      max (max (max 0 (0 + 1)) (off1 + 1)) (off2 + 1) = n := by decide

private theorem offsets_4_15_fin :
    ∀ k : Fin 16, 4 ≤ k.val →
      let n := k.val; let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 4#64).toNat
      let off3 := n - 4; let off2 := off3 - off1
      off1 ≤ off3 ∧ off1 ≤ 4 ∧ off1 + 4 ≤ n ∧ off2 ≤ max 4 (off1 + 4) ∧ off2 + 4 ≤ n ∧
      off3 ≤ max (max 4 (off1 + 4)) (off2 + 4) ∧ off3 + 4 ≤ n ∧
      max (max (max (max 0 (0 + 4)) (off1 + 4)) (off2 + 4)) (off3 + 4) = n := by decide

private theorem offsets_16_63_fin :
    ∀ k : Fin 64, 16 ≤ k.val →
      let n := k.val; let off1 := ((BitVec.ofNat 64 n >>> 1) &&& 16#64).toNat
      let off3 := n - 16; let off2 := off3 - off1
      off1 ≤ off3 ∧ off1 ≤ 16 ∧ off1 + 16 ≤ n ∧ off2 ≤ max 16 (off1 + 16) ∧ off2 + 16 ≤ n ∧
      off3 ≤ max (max 16 (off1 + 16)) (off2 + 16) ∧ off3 + 16 ≤ n ∧
      max (max (max (max 0 (0 + 16)) (off1 + 16)) (off2 + 16)) (off3 + 16) = n := by decide

private theorem ge64_arith {n low : Nat} (hn : 64 ≤ n) (hlow : low < 16) :
    let head := 16 - low; let rem := n - head; let extra := rem / 16 - 1
    head ≤ 16 ∧ head ≤ n ∧ rem / 16 = extra + 1 ∧
    head + 16 * (extra + 1) ≤ n ∧ n - 16 ≤ head + 16 * (extra + 1) :=
  ⟨by omega, by omega, by omega, by omega, by omega⟩

/-! ## 2. Shallow `Origins` Invariant, V4 Spec, & World-State Load/Store Steppers -/

private def memcpyV4Spec (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) : V4CallSpec SepProp where
  cc := 0
  pre := fun args =>
    match args with
    | [.int .w64 dst, .int .w64 src, .int .w64 n] =>
      ⌜dstBs.length = n.toNat ∧ srcBs.length = n.toNat ∧
        dst.toNat + n.toNat ≤ 2 ^ 64 ∧ src.toNat + n.toNat ≤ 2 ^ 64⌝ ∗
      ptsTo dst .full dstBs ∗ ptsTo src dq srcBs
    | _ => ⌜False⌝
  post := fun args rets =>
    match args, rets with
    | [.int .w64 dst, .int .w64 src, _], [.int .w64 ret0] =>
      ptsTo dst .full srcBs ∗ ptsTo src dq srcBs ∗ ⌜ret0 = dst⌝
    | _, _ => ⌜False⌝

/-- Two-origin shallow memory invariant (`0 := dst [.mut]`, `1 := src [.immut dq]`) recording that
    the first `k` bytes of destination match `srcBs`. -/
private def memcpyMemInv (dst src : BitVec 64) (dq : Dfrac) (srcBs : Bytes)
    (k : Nat) (st : MemState) : Prop :=
  st.origins = [some ⟨.mut, ⟨dst, srcBs.length⟩⟩, some ⟨.immut dq, ⟨src, srcBs.length⟩⟩] ∧
  st.WellSized ∧ st.readOrigin 1 = srcBs ∧ (st.readOrigin 0).take k = srcBs.take k

private theorem interp_mutImmut_eq {st : MemState} {dst src : BitVec 64} {dq : Dfrac} {len : Nat}
    (horig : st.origins = [some ⟨.mut, ⟨dst, len⟩⟩, some ⟨.immut dq, ⟨src, len⟩⟩]) :
    interp (L := AtomSep.IPM.instIpmLogicAtomSep) st =
      (ptsTo dst .full (st.readOrigin 0) ∗ ptsTo src dq (st.readOrigin 1)) := by
  simp only [interp, horig, interpFrom, Kind.dq, MemState.readOrigin,
    ipm_atomsep_sepConj, ipm_atomsep_emp, ipm_atomsep_ptsTo, sepConj_emp]

/-- Reduce a projected `(L2.dceBlock ...).term` and step `wpTerm` (works around `wp_erased_term`
    missing `Expr.proj` after `V4Block.term` projection reduction). -/
local macro "step_l2_term" : tactic =>
  `(tactic| (
    rw [← arm64_logic_entails]
    first
    | refine ProofLib.V4.Tactics.wpTerm_ret_erased (A := arm64V4Arch) ?_
    | refine ProofLib.V4.Tactics.wpTerm_br_erased (A := arm64V4Arch) ?_
    | refine ProofLib.V4.Tactics.wpTerm_condBr_erased (A := arm64V4Arch) ?_
    simp only [envGetList, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux, List.length_nil,
      L2.cmpPredInvert, evalCorePureOp, evalCmpPred, argAt, Val.asInt_int, Val.asBool,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.map,
      envGet, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
      Val.encodeLE, W.bits, Nat.reduceAdd, arm64_logic_entails, arm64_logic_sepConj]))

/-- Width-polymorphic shallow load from immutable source origin `1` via `wpOps_load_world_erased`. -/
private theorem step_load_src
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {mw : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {kCont : List Val → SepProp}
    {dst src : BitVec 64} {dq : Dfrac} {srcBs : Bytes} {k : Nat}
    {w : WorldState Unit} {F : SepProp}
    (off W : Nat) (hW : mw.bytes = W := by rfl)
    (hInv : memcpyMemInv dst src dq srcBs k w.mem)
    (hSrcNW : src.toNat + srcBs.length ≤ 2 ^ 64) (hbnd : off + W ≤ srcBs.length)
    (hAddr : (envGet env addrVar).as64 = src + BitVec.ofNat 64 off)
    (hCont : (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest
        (Val.decodeLE mw ((srcBs.drop off).take W) :: env) kCont) :
    (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit (.load mw addrVar :: rest) env kCont := by
  subst hW
  rcases hInv with ⟨horig, hws, hsrc, _⟩
  let s : Slice := ⟨1, off, mw.bytes⟩
  have ho : w.mem.origins[s.origin]? = some (some ⟨.immut dq, ⟨src, srcBs.length⟩⟩) := by simp [horig, s]
  have hres : Resolves w.mem.origins (envGet env addrVar).as64 mw.bytes s :=
    ⟨rfl, ⟨.immut dq, ⟨src, srcBs.length⟩⟩, ho, hSrcNW, by dsimp [s]; exact hbnd, hAddr⟩
  refine wpOps_load_world_erased ho hres hws ?_
  have hread : w.mem.readSlice s = (srcBs.drop off).take mw.bytes := by
    simp only [MemState.readSlice, s]; change ((w.mem.readOrigin 1).drop off).take mw.bytes = _; rw [hsrc]
  rw [hread]; exact hCont

/-- Width-polymorphic shallow store to mutable destination origin `0` via `wpOps_store_world_erased`,
    framing source origin `1` by `v4_origin_rw` and advancing the copied prefix to `max k (off + W)`. -/
private theorem step_store_dst
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    {mw : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {kCont : List Val → SepProp}
    {dst src : BitVec 64} {dq : Dfrac} {srcBs : Bytes} {k : Nat}
    {w : WorldState Unit} {F : SepProp}
    (off W : Nat) (hW : mw.bytes = W := by rfl)
    (hInv : memcpyMemInv dst src dq srcBs k w.mem)
    (hDstNW : dst.toNat + srcBs.length ≤ 2 ^ 64)
    (hk_le : k ≤ srcBs.length) (hoff_le : off ≤ k) (hbnd : off + W ≤ srcBs.length)
    (hAddr : (envGet env addrVar).as64 = dst + BitVec.ofNat 64 off)
    (hVal : envGet env valVar = Val.decodeLE mw ((srcBs.drop off).take W))
    (hCont : ∀ w' : WorldState Unit,
      memcpyMemInv dst src dq srcBs (max k (off + W)) w'.mem →
      (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w' ∗ F) ⊢
        wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit rest env kCont) :
    (interpWorld (ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)) w ∗ F) ⊢
      wpOps arm64V4Arch .erased envCtx { tlsBase := 0#64 } ab onExit
        (.store mw addrVar valVar :: rest) env kCont := by
  subst hW
  rcases hInv with ⟨horig, hws, hsrc, hpref⟩
  let s : Slice := ⟨0, off, mw.bytes⟩
  have ho : w.mem.origins[s.origin]? = some (some ⟨.mut, ⟨dst, srcBs.length⟩⟩) := by simp [horig, s]
  have hw : Writable w.mem.origins s := ⟨⟨.mut, ⟨dst, srcBs.length⟩⟩, ho, rfl, hDstNW, by dsimp [s]; exact hbnd⟩
  have hres : Resolves w.mem.origins (envGet env addrVar).as64 mw.bytes s :=
    ⟨rfl, ⟨.mut, ⟨dst, srcBs.length⟩⟩, ho, hDstNW, by dsimp [s]; exact hbnd, hAddr⟩
  refine wpOps_store_world_erased hw hres hws ?_
  rw [show Val.encodeLE mw (envGet env valVar) = (srcBs.drop off).take mw.bytes from
        hVal ▸ Val.encodeLE_decodeLE mw (by simp; omega)]
  let w' := w.withMem (w.mem.writeSlice s ((srcBs.drop off).take mw.bytes))
  have hws' : w'.mem.WellSized :=
    wellSized_writeSlice hws (by simp [s]; omega) fun o ho' => by
      rw [ho] at ho'; injection ho' with ho'; injection ho' with ho'; subst ho'; exact hbnd
  have hsrc' : w'.mem.readOrigin 1 = srcBs := by
    dsimp only [w', WorldState.withMem, s]; v4_origin_rw; exact hsrc
  have hlen0 : (w.mem.readOrigin 0).length = srcBs.length :=
    hws 0 ⟨.mut, ⟨dst, srcBs.length⟩⟩ (by simp [horig])
  have hpref' : (w'.mem.readOrigin 0).take (max k (off + mw.bytes)) = srcBs.take (max k (off + mw.bytes)) :=
    spliceBytes_copy_prefix hlen0 hpref hk_le hoff_le hbnd
  exact hCont w' ⟨horig, hws', hsrc', hpref'⟩

/-! ## 3. `RegionLiftTerm` Verification of All Five `memcpy_l2` Size Paths -/

private theorem memcpy_regionLift
    {envCtx : Arm64EnvCtx} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect Arm64.RegWidth) → Prop}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) (dst src n : BitVec 64)
    (hsrc_len : srcBs.length = n.toNat)
    (hDstNW : dst.toNat + srcBs.length ≤ 2 ^ 64) (hSrcNW : src.toNat + srcBs.length ≤ 2 ^ 64) :
    let unitSpec := ShallowState.unit (L := AtomSep.IPM.instIpmLogicAtomSep)
    let post := fun rets =>
      (memcpyV4Spec dq dstBs srcBs).post [.int .w64 dst, .int .w64 src, .int .w64 n] rets
    let entryPre : List Val → WorldState Unit → Prop := fun args w =>
      args = [.int .w64 dst, .int .w64 src, .int .w64 n] ∧ memcpyMemInv dst src dq srcBs 0 w.mem
    RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memcpy_l2 ab
      post post onExit unitSpec
      { entry := 0, bodyBlocks := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10], exits := [] }
      entryPre (fun _ _ _ => False) := by
  intro unitSpec post entryPre
  let RLift := RegionLiftTerm arm64V4Arch .erased envCtx { tlsBase := 0#64 } memcpy_l2 ab
    post post onExit unitSpec
  have hn_eq : n = BitVec.ofNat 64 srcBs.length := hsrc_len ▸ bv64_eq_ofNat_toNat n
  have hn_lt : srcBs.length < 2 ^ 64 := hsrc_len ▸ n.isLt
  have closeRet : ∀ (w : WorldState Unit) (F : SepProp),
      memcpyMemInv dst src dq srcBs srcBs.length w.mem →
      (interpWorld unitSpec w ∗ F) ⊢ post [.int .w64 dst] := fun w F ⟨horig, hws, hsrc, hpref⟩ => by
    have heq0 : w.mem.readOrigin 0 = srcBs :=
      eq_of_take_length (hws 0 ⟨.mut, ⟨dst, srcBs.length⟩⟩ (by simp [horig])) hpref
    simp only [unitSpec, post, memcpyV4Spec, interpWorld, ShallowState.unit,
      ipm_atomsep_sepConj, ipm_atomsep_emp, sepConj_emp]
    change (interp (L := AtomSep.IPM.instIpmLogicAtomSep) w.mem ∗ F) ⊢ _
    rw [interp_mutImmut_eq horig, heq0, hsrc]
    exact Entails.trans (sepConj_elim_left _ F)
      (Entails.trans (pure_sepConj_intro_left trivial (Entails.refl _)) (by sep_perm))
  let donePre : List Val → WorldState Unit → Prop := fun args w =>
    args = [.int .w64 dst] ∧ memcpyMemInv dst src dq srcBs srcBs.length w.mem
  -- Block 6: shared return block
  have hBlk6 : RLift { entry := 6, bodyBlocks := [6], exits := [] } donePre (fun _ _ _ => False) := by
    intro args w F hPre _; rcases hPre with ⟨rfl, hInv⟩
    simp only [arm64_logic_entails, arm64_logic_sepConj]
    wp_erased_steps; step_l2_term; exact closeRet w F hInv
  -- Block 3: `1 ≤ n ≤ 3`
  have hBlk3 : RLift { entry := 3, bodyBlocks := [3], exits := [] }
      (fun args w => entryPre args w ∧ 1 ≤ srcBs.length ∧ srcBs.length ≤ 3) (fun _ _ _ => False) := by
    intro args w F ⟨hPre, hn_lo, hn_hi⟩ _; rcases hPre with ⟨rfl, hInv⟩
    simp only [arm64_logic_entails, arm64_logic_sepConj]
    let off1 := (BitVec.ofNat 64 srcBs.length >>> 1).toNat
    let off2 := srcBs.length - 1
    have hfin := offsets_1_3_fin ⟨srcBs.length, by omega⟩ hn_lo; dsimp only at hfin
    rcases hfin with ⟨hoff1_bnd, hoff2_bnd, hoff1_le, hoff2_le, hmax_end⟩
    have hoff1_bv : n >>> 1 = BitVec.ofNat 64 off1 := by rw [hn_eq]; exact bv64_eq_ofNat_toNat _
    have hoff2_bv : n - 1#64 = BitVec.ofNat 64 off2 := hn_eq ▸ bv64_ofNat_sub hn_lo
    wp_erased_steps
    refine step_load_src 0 1 rfl hInv hSrcNW (by omega)
      (by simp [envGet, L2.Fact.resolveAlias, L2.Fact.resolveAliasAux]) ?_; wp_erased_steps
    refine step_load_src off2 1 rfl hInv hSrcNW hoff2_bnd (by simp [envGet, hoff2_bv]) ?_
    refine step_store_dst 0 1 rfl hInv hDstNW (by omega) (by omega) (by omega) (by simp [envGet]) rfl
      fun w1 hInv1 => ?_; wp_erased_steps
    refine step_load_src off1 1 rfl hInv1 hSrcNW hoff1_bnd (by simp [envGet, hoff1_bv]) ?_; wp_erased_steps
    refine step_store_dst off1 1 rfl hInv1 hDstNW (by omega) (by omega) hoff1_bnd
      (by simp [envGet, hoff1_bv]) rfl fun w2 hInv2 => ?_; wp_erased_steps
    refine step_store_dst off2 1 rfl hInv2 hDstNW (by omega) (by omega) hoff2_bnd
      (by simp [envGet, hoff2_bv]) rfl fun w3 hInv3 => ?_
    wp_erased_steps; step_l2_term; rw [hmax_end] at hInv3; exact closeRet w3 F hInv3
  -- Block 7: `4 ≤ n ≤ 15`
  have hBlk7 : RLift { entry := 7, bodyBlocks := [7], exits := [] }
      (fun args w => entryPre args w ∧ 4 ≤ srcBs.length ∧ srcBs.length ≤ 15) (fun _ _ _ => False) := by
    intro args w F ⟨hPre, hn_lo, hn_hi⟩ _; rcases hPre with ⟨rfl, hInv⟩
    simp only [arm64_logic_entails, arm64_logic_sepConj]
    let off1 := ((BitVec.ofNat 64 srcBs.length >>> 1) &&& 4#64).toNat
    let off3 := srcBs.length - 4; let off2 := off3 - off1
    have hfin := offsets_4_15_fin ⟨srcBs.length, by omega⟩ hn_lo; dsimp only at hfin
    rcases hfin with ⟨hoff1_le3, hoff1_le4, hoff1_bnd, hoff2_le, hoff2_bnd, hoff3_le, hoff3_bnd, hmax_end⟩
    have hoff1_bv : (n >>> 1) &&& 4#64 = BitVec.ofNat 64 off1 := by rw [hn_eq]; exact bv64_eq_ofNat_toNat _
    have hoff3_bv : n - 4#64 = BitVec.ofNat 64 off3 := hn_eq ▸ bv64_ofNat_sub hn_lo
    have hoff2_bv : (n - 4#64) - ((n >>> 1) &&& 4#64) = BitVec.ofNat 64 off2 := by
      rw [hoff3_bv, hoff1_bv]; exact bv64_ofNat_sub hoff1_le3
    wp_erased_steps
    refine step_load_src 0 4 rfl hInv hSrcNW (by omega) (by simp [envGet]) ?_; wp_erased_steps
    refine step_store_dst 0 4 rfl hInv hDstNW (by omega) (by omega) (by omega) (by simp [envGet]) rfl
      fun w1 hInv1 => ?_; wp_erased_steps
    refine step_load_src off1 4 rfl hInv1 hSrcNW hoff1_bnd (by simp [envGet, hoff1_bv]) ?_; wp_erased_steps
    refine step_store_dst off1 4 rfl hInv1 hDstNW (by omega) (by omega) hoff1_bnd
      (by simp [envGet, hoff1_bv]) rfl fun w2 hInv2 => ?_; wp_erased_steps
    refine step_load_src off2 4 rfl hInv2 hSrcNW hoff2_bnd (by simp [envGet, hoff2_bv]) ?_; wp_erased_steps
    refine step_load_src off3 4 rfl hInv2 hSrcNW hoff3_bnd (by simp [envGet, hoff3_bv]) ?_; wp_erased_steps
    refine step_store_dst off2 4 rfl hInv2 hDstNW (by omega) (by omega) hoff2_bnd
      (by simp [envGet, hoff2_bv]) rfl fun w3 hInv3 => ?_; wp_erased_steps
    refine step_store_dst off3 4 rfl hInv3 hDstNW (by omega) (by omega) hoff3_bnd
      (by simp [envGet, hoff3_bv]) rfl fun w4 hInv4 => ?_
    wp_erased_steps; step_l2_term; rw [hmax_end] at hInv4; exact closeRet w4 F hInv4
  -- Block 5: `16 ≤ n ≤ 63` → Block 6 via `regionLiftTerm_seq`
  have hBlk5Step : RLift { entry := 5, bodyBlocks := [5], exits := [6] }
      (fun args w => entryPre args w ∧ 16 ≤ srcBs.length ∧ srcBs.length ≤ 63) (fun _ => donePre) := by
    intro args w F ⟨hPre, hn_lo, hn_hi⟩ hExit; rcases hPre with ⟨rfl, hInv⟩
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    let off1 := ((BitVec.ofNat 64 srcBs.length >>> 1) &&& 16#64).toNat
    let off3 := srcBs.length - 16; let off2 := off3 - off1
    have hfin := offsets_16_63_fin ⟨srcBs.length, by omega⟩ hn_lo; dsimp only at hfin
    rcases hfin with ⟨hoff1_le3, hoff1_le16, hoff1_bnd, hoff2_le, hoff2_bnd, hoff3_le, hoff3_bnd, hmax_end⟩
    have hoff1_bv : (n >>> 1) &&& 16#64 = BitVec.ofNat 64 off1 := by rw [hn_eq]; exact bv64_eq_ofNat_toNat _
    have hoff3_bv : n - 16#64 = BitVec.ofNat 64 off3 := hn_eq ▸ bv64_ofNat_sub hn_lo
    have hoff2_bv : (n - 16#64) - ((n >>> 1) &&& 16#64) = BitVec.ofNat 64 off2 := by
      rw [hoff3_bv, hoff1_bv]; exact bv64_ofNat_sub hoff1_le3
    wp_erased_steps
    refine step_load_src 0 16 rfl hInv hSrcNW (by omega) (by simp [envGet]) ?_; wp_erased_steps
    refine step_load_src off3 16 rfl hInv hSrcNW hoff3_bnd (by simp [envGet, hoff3_bv]) ?_; wp_erased_steps
    refine step_store_dst 0 16 rfl hInv hDstNW (by omega) (by omega) (by omega) (by simp [envGet]) rfl
      fun w1 hInv1 => ?_; wp_erased_steps
    refine step_load_src off1 16 rfl hInv1 hSrcNW hoff1_bnd (by simp [envGet, hoff1_bv]) ?_; wp_erased_steps
    refine step_store_dst off1 16 rfl hInv1 hDstNW (by omega) (by omega) hoff1_bnd
      (by simp [envGet, hoff1_bv]) rfl fun w2 hInv2 => ?_; wp_erased_steps
    refine step_load_src off2 16 rfl hInv2 hSrcNW hoff2_bnd (by simp [envGet, hoff2_bv]) ?_; wp_erased_steps
    refine step_store_dst off2 16 rfl hInv2 hDstNW (by omega) (by omega) hoff2_bnd
      (by simp [envGet, hoff2_bv]) rfl fun w3 hInv3 => ?_; wp_erased_steps
    refine step_store_dst off3 16 rfl hInv3 hDstNW (by omega) (by omega) hoff3_bnd
      (by simp [envGet, hoff3_bv]) rfl fun w4 hInv4 => ?_
    wp_erased_steps; step_l2_term; rw [hmax_end] at hInv4
    exact hExit 6 [.int .w64 dst] w4 (by simp) ⟨rfl, hInv4⟩
  have hBlk5 : RLift { entry := 5, bodyBlocks := [5, 6], exits := [] }
      (fun args w => entryPre args w ∧ 16 ≤ srcBs.length ∧ srcBs.length ≤ 63) (fun _ _ _ => False) :=
    regionLiftTerm_seq (rv₁ := { entry := 5, bodyBlocks := [5], exits := [6] }) rfl hBlk5Step
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hBlk6
  -- Block 10: `n ≥ 64` tail (last 16 bytes + return)
  let tailPre : List Val → WorldState Unit → Prop := fun args w =>
    ∃ k : Nat, args = [.int .w64 dst, .int .w64 src, .int .w64 n] ∧
      16 ≤ srcBs.length ∧ srcBs.length - 16 ≤ k ∧ k ≤ srcBs.length ∧
      memcpyMemInv dst src dq srcBs k w.mem
  have hBlk10 : RLift { entry := 10, bodyBlocks := [10], exits := [] } tailPre (fun _ _ _ => False) := by
    intro args w F hPre _; rcases hPre with ⟨k, rfl, hn_lo, hk_lo, hk_hi, hInv⟩
    simp only [arm64_logic_entails, arm64_logic_sepConj]
    have htail_bv : n - 16#64 = BitVec.ofNat 64 (srcBs.length - 16) := hn_eq ▸ bv64_ofNat_sub hn_lo
    wp_erased_steps
    refine step_load_src (srcBs.length - 16) 16 rfl hInv hSrcNW (by omega)
      (by simp [envGet, htail_bv]) ?_; wp_erased_steps
    refine step_store_dst (srcBs.length - 16) 16 rfl hInv hDstNW hk_hi hk_lo (by omega)
      (by simp [envGet, htail_bv]) rfl fun w' hInv' => ?_
    wp_erased_steps; step_l2_term
    rw [show max k (srcBs.length - 16 + 16) = srcBs.length by omega] at hInv'
    exact closeRet w' F hInv'
  -- Block 9: `n ≥ 64` aligned 16-byte SIMD loop via `regionLiftTerm_loop`
  let loopInv : List Val → WorldState Unit → Prop := fun args w =>
    ∃ extra curOff k : Nat,
      args = [.int .w64 dst, .int .w64 src, .int .w64 n,
              .int .w64 (BitVec.ofNat 64 (extra + 1)),
              .int .w64 (dst + BitVec.ofNat 64 curOff),
              .int .w64 (src + BitVec.ofNat 64 curOff)] ∧
      16 ≤ srcBs.length ∧ k ≤ srcBs.length ∧ curOff ≤ k ∧
      curOff + 16 * (extra + 1) ≤ srcBs.length ∧ srcBs.length - 16 ≤ curOff + 16 * (extra + 1) ∧
      memcpyMemInv dst src dq srcBs k w.mem
  let loopMeas : List Val → WorldState Unit → Nat := fun args _ =>
    match args with | [_, _, _, iters, _, _] => iters.as64.toNat | _ => 0
  have hBlk9Loop : RLift { entry := 9, bodyBlocks := [9], exits := [10] } loopInv (fun _ => tailPre) := by
    refine regionLiftTerm_loop loopInv loopMeas (fun _ => tailPre) fun m => ?_
    intro args w F ⟨hInv, hMeas⟩ hExit
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    rcases hInv with ⟨extra, curOff, k, rfl, hn_lo, hk_le, hcur_le, hloop_bnd, htail_le, hMem⟩
    have hm : m = extra + 1 := by
      have h1 : (BitVec.ofNat 64 (extra + 1)).toNat = extra + 1 := by
        simp [Nat.mod_eq_of_lt (by omega : extra + 1 < 2 ^ 64)]
      dsimp only [loopMeas, Val.as64] at hMeas; omega
    wp_erased_steps
    refine step_load_src curOff 16 rfl hMem hSrcNW (by omega) (by simp [envGet]) ?_; wp_erased_steps
    refine step_store_dst curOff 16 rfl hMem hDstNW hk_le hcur_le (by omega) (by simp [envGet]) rfl
      fun w' hMem' => ?_
    wp_erased_steps; step_l2_term
    cases extra with
    | zero =>
      simp only [Nat.zero_add, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      exact hExit 10 _ w' (by simp)
        (Or.inr ⟨by simp, max k (curOff + 16), rfl, hn_lo, by omega, by omega, hMem'⟩)
    | succ extra' =>
      have hne : (BitVec.ofNat 64 (extra' + 1 + 1) != 1#64) = true := by
        simp only [bne_iff_ne, ne_eq]; intro h; have ht := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : extra' + 1 + 1 < 2 ^ 64)] at ht; omega
      have hsub : BitVec.ofNat 64 (extra' + 1 + 1) - 1#64 = BitVec.ofNat 64 (extra' + 1) := by
        simpa using bv64_ofNat_sub (a := extra' + 1 + 1) (b := 1) (by omega)
      have hdst_next : dst + BitVec.ofNat 64 curOff + 16#64 = dst + BitVec.ofNat 64 (curOff + 16) := by simp
      have hsrc_next : src + BitVec.ofNat 64 curOff + 16#64 = src + BitVec.ofNat 64 (curOff + 16) := by simp
      simp only [hne, ↓reduceIte, hsub, hdst_next, hsrc_next]
      refine hExit 9 _ w' (by simp) (Or.inl ⟨rfl, ⟨extra', curOff + 16, max k (curOff + 16), rfl,
        hn_lo, by omega, by omega, by omega, by omega, hMem'⟩, ?_⟩)
      dsimp only [loopMeas, Val.as64]; simp [Nat.mod_eq_of_lt (by omega : extra' + 1 < 2 ^ 64)]; omega
  have hBlk9 : RLift { entry := 9, bodyBlocks := [9, 10], exits := [] } loopInv (fun _ _ _ => False) :=
    regionLiftTerm_seq (rv₁ := { entry := 9, bodyBlocks := [9], exits := [10] }) rfl hBlk9Loop
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hBlk10
  -- Block 8: `n ≥ 64` aligned prologue → Block 9 via `regionLiftTerm_seq`
  have hBlk8Step : RLift { entry := 8, bodyBlocks := [8], exits := [9] }
      (fun args w => entryPre args w ∧ 64 ≤ srcBs.length) (fun _ => loopInv) := by
    intro args w F ⟨hPre, hn_lo⟩ hExit; rcases hPre with ⟨rfl, hInv⟩
    simp only [arm64_logic_entails, arm64_logic_sepConj] at hExit ⊢
    let low := (src &&& 15#64).toNat; let head := 16 - low
    let rem := srcBs.length - head; let extra := rem / 16 - 1
    have hlow_lt : low < 16 := bv64_and_15_lt src
    obtain ⟨hhead_le16, hhead_le_n, hiters_eq, hloop_bnd, htail_le⟩ := ge64_arith hn_lo hlow_lt
    have hhead_bv : BitVec.zeroExtend 64 16#32 - (src &&& 15#64) = BitVec.ofNat 64 head := by
      change 16#64 - (src &&& 15#64) = BitVec.ofNat 64 head
      rw [bv64_eq_ofNat_toNat (src &&& 15#64)]; exact bv64_ofNat_sub (Nat.le_of_lt hlow_lt)
    have hrem_bv : n - BitVec.ofNat 64 head = BitVec.ofNat 64 rem := hn_eq ▸ bv64_ofNat_sub hhead_le_n
    have hiters_bv : (n - (BitVec.zeroExtend 64 16#32 - (src &&& 15#64))) >>> 4 =
        BitVec.ofNat 64 (extra + 1) := by rw [hhead_bv, hrem_bv, bv64_ofNat_lsr4 (by omega), hiters_eq]
    wp_erased_steps
    refine step_load_src 0 16 rfl hInv hSrcNW (by omega) (by simp [envGet]) ?_; wp_erased_steps
    refine step_store_dst 0 16 rfl hInv hDstNW (by omega) (by omega) (by omega) (by simp [envGet]) rfl
      fun w1 hInv1 => ?_
    wp_erased_steps; step_l2_term; rw [hiters_bv, hhead_bv]
    exact hExit 9 _ w1 (by simp)
      ⟨extra, head, max 0 (0 + 16), rfl, by omega, by omega, by omega, hloop_bnd, htail_le, hInv1⟩
  have hBlk8 : RLift { entry := 8, bodyBlocks := [8, 9, 10], exits := [] }
      (fun args w => entryPre args w ∧ 64 ≤ srcBs.length) (fun _ _ _ => False) :=
    regionLiftTerm_seq (rv₁ := { entry := 8, bodyBlocks := [8], exits := [9] }) rfl hBlk8Step
      fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact hBlk9
  -- Entry dispatch tree (`0` → `{1, 4}` → `{2, 7, 5, 8}` → `{6, 3}`)
  intro args w F hPre _; simp only [arm64_logic_entails, arm64_logic_sepConj]
  rcases hPre with ⟨rfl, hInv⟩
  wp_erased_steps; step_l2_term
  wp_erased_split hgt15
  · have hge16 : 16 ≤ srcBs.length := bv64_ult_const_true (c := 15) (by decide) hsrc_len hgt15
    wp_erased_steps; step_l2_term
    wp_erased_split hgt63
    · exact hBlk8 _ w F ⟨⟨rfl, hInv⟩, bv64_ult_const_true (c := 63) (by decide) hsrc_len hgt63⟩
        (fun _ _ _ hm => by cases hm)
    · exact hBlk5 _ w F ⟨⟨rfl, hInv⟩, hge16, bv64_ult_const_false (c := 63) (by decide) hsrc_len hgt63⟩
        (fun _ _ _ hm => by cases hm)
  · have hle15 : srcBs.length ≤ 15 := bv64_ult_const_false (c := 15) (by decide) hsrc_len hgt15
    wp_erased_steps; step_l2_term
    wp_erased_split hgt3
    · exact hBlk7 _ w F ⟨⟨rfl, hInv⟩, bv64_ult_const_true (c := 3) (by decide) hsrc_len hgt3, hle15⟩
        (fun _ _ _ hm => by cases hm)
    · have hle3 : srcBs.length ≤ 3 := bv64_ult_const_false (c := 3) (by decide) hsrc_len hgt3
      wp_erased_steps; step_l2_term
      wp_erased_split hzero
      · have hlen0 : srcBs.length = 0 := by simpa [LawfulBEq.eq_of_beq hzero] using hsrc_len
        exact hBlk6 _ w F ⟨rfl, hlen0 ▸ hInv⟩ (fun _ _ _ hm => by cases hm)
      · have hpos : 1 ≤ srcBs.length := Nat.pos_of_ne_zero fun hz => by
          have hn0 : n = 0#64 := BitVec.eq_of_toNat_eq (by rw [← hsrc_len, hz]; rfl)
          rw [hn0] at hzero; contradiction
        exact hBlk3 _ w F ⟨⟨rfl, hInv⟩, hpos, hle3⟩ (fun _ _ _ hm => by cases hm)

/-! ## 4. Top-Level `memcpy` Atom & `@[fn_spec "memcpy"]` Contracts -/

public section

/-- `memcpyAtom` satisfies `memcpySpec dq dstBs srcBs`. -/
theorem memcpy_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  let envCtx : Arm64EnvCtx := Arm64EnvCtx.empty (fun _ => 0#64) memcpy_ccTable
  have hLower := memcpy_lowerSound onExit pl (CodeAtomLoaded memcpyAtom pl) envCtx
    (Entails.refl _) (Entails.trans (affine_elim _) (atomVeneersLoaded_of_noRelocs rfl))
  have hAbi : AbiCallOk onExit (pl.atomAddr memcpyAtom.id) (CodeAtomLoaded memcpyAtom pl)
      (V4CallSpec.toAbiSpec memcpy_cc (memcpy_hints.frameSize + memcpy_hints.maxCalleeStack)
        (memcpyV4Spec dq dstBs srcBs)) := by
    refine abiCallOk_of_abiLowerSoundTermNoTpidr_noAllocas rfl hLower fun args ab => ?_
    dsimp only [memcpyV4Spec]
    split
    · rename_i dst src n
      refine pure_sepConj_elim_left fun ⟨hdst_len, hsrc_len, hDstNW, hSrcNW⟩ => ?_
      have hlenEq : dstBs.length = srcBs.length := hdst_len.trans hsrc_len.symm
      let w0 : WorldState Unit := ⟨MemState.ofMutImmut dst dstBs src dq srcBs, ()⟩
      have hLift := memcpy_regionLift (envCtx := envCtx) (ab := ab)
        (onExit := fun out _ => onExit out) dq dstBs srcBs dst src n
        hsrc_len (hsrc_len ▸ hDstNW) (hsrc_len ▸ hSrcNW)
      have hWp := wpFnTerm_of_regionLiftTerm (A := arm64V4Arch) (F := emp) rfl rfl hLift
        (args := [.int .w64 dst, .int .w64 src, .int .w64 n]) (w := w0)
        ⟨rfl, by simp [w0, MemState.ofMutImmut, hlenEq],
          MemState.wellSized_ofMutImmut dst dstBs src dq srcBs, rfl, by simp⟩
      change (interpWorld (L := AtomSep.IPM.instIpmLogicAtomSep) ShallowState.unit w0 ∗ emp) ⊢ _ at hWp
      rw [interpWorld_unit_eq (L := AtomSep.IPM.instIpmLogicAtomSep), interp_ofMutImmut, sepConj_emp] at hWp
      exact hWp
    · exact pure_elim False.elim
  exact AbiCallOk.conseq (by dsimp only [memcpySpec, memcpy_hints]; omega)
    (fun _ => Entails.refl _) (fun _ _ => Entails.refl _) hAbi

/-- `memcpyAtom` satisfies `memcpyUninitSpec dq srcBs`. -/
theorem memcpy_uninit_atom_ok (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (dq : Dfrac) (srcBs : List (BitVec 8)) :
    AbiCallOk onExit (pl.atomAddr memcpyAtom.id)
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  intro rb cap hsp hcap
  dsimp only [memcpyUninitSpec]
  refine Reaches.mono_pre
    (P' := ptsToUninit rb.x0 rb.x2.toNat ∗
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ⌜srcBs.length = rb.x2.toNat ∧
          rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
        ptsTo rb.x1 dq srcBs)) (by sep_perm) ?_
  refine Reaches.materialize_uninit rb.x0 rb.x2.toNat fun dstBs hdst_len => ?_
  refine Reaches.mono_pre ?_ (memcpy_atom_ok onExit pl dq dstBs srcBs rb cap hsp hcap)
  dsimp only [memcpySpec]
  refine Entails.trans (Q := ⌜srcBs.length = rb.x2.toNat ∧
        rb.x0.toNat + rb.x2.toNat ≤ 2 ^ 64 ∧ rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 64⌝ ∗
      (CodeAtomLoaded memcpyAtom pl ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ptsTo rb.x0 .full dstBs ∗ ptsTo rb.x1 dq srcBs))
    (by sep_perm) (pure_sepConj_elim_left fun h =>
      Entails.trans (pure_sepConj_intro_left (And.intro hdst_len h) Entails.rfl) (by sep_perm))

@[fn_spec "memcpy"]
theorem memcpy_uninit_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpyUninitSpec dq srcBs) := by
  rw [hsym]; exact memcpy_uninit_atom_ok onExit pl dq srcBs

@[fn_spec "memcpy"]
theorem memcpy_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (dq : Dfrac) (dstBs srcBs : List (BitVec 8))
    (hsym : pl.symAddr "memcpy" = pl.atomAddr memcpyAtom.id) :
    AbiCallOk onExit (pl.symAddr "memcpy")
      (CodeAtomLoaded memcpyAtom pl) (memcpySpec dq dstBs srcBs) := by
  rw [hsym]; exact memcpy_atom_ok onExit pl dq dstBs srcBs

end

end VerifiedLibraries.Musl
