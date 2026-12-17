/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.AutoCompileMiscInline  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Templates.WrapPreKey  -- proof-setup: allow-public-import

/-!
# Shared inline-op functors & lemmas (`CompileRegimeInline`)

Untrusted. Unified `DetTB` / `ProPre` → `InlineOp.OK` + `InlineOp.OKT` + `TblBnd` functors,
shared LEB128 `VSpec` lemmas, and shared byte-slice postcondition helpers for `Inline*`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.CompileRegimeInline

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits wordsFor)
open _root_.ReductionDsl (Sig Ty Ops Expr atomicSig bits)
open RamLib.Spec (BlockAt)
open Interface (numRegs regFp regHp Repr BlobAt)
open Compose (FinPost)
open ExprCompile (codeUn)
open CodeSize (wideSum)
open CodeSizeCompile (genW_un)
open CodeSizeDepth (genW_mono_L)
open MacroExtDet (DetB)
open MacroWord.Nav (fits_mono)
open MacroExt (ExprOK.unaryDet opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineConvOps (castCodBase)
open InlineBytesOps (det_lift finPost_of_tail capK)
open Touched.Basic (GenOKT genTouched_un InlineOp.OKT InlineTbl.OKT BlockExitsTouched)
open Templates.BitStream (sb unpackWords_eq_iff_sb testBit_false_of_lt_pow)
open Templates.BitCopy (xF)
open Templates.ConvFin (wordsFor_le_self)
open Templates.BlobCopy (fl_take fl_drop)
open Templates.BytesFin (ProPre TailPost)
open Templates.BytesOps (enc_len enc_gD_fl enc_gD_last sb_blob_fl gD_take gD_drop)
open Templates.Varint (vbyte vbyte_succ)
open Templates.SpqrAssemble (DetTB detTB_toDetB detTB_toBlockExitsTouched)
open Templates.WrapPreKey (VSpec)
open AutoCompileMiscInline (blk_r singleTbl_bnd)

local notation "Cfg" => RAMCfg numRegs
local notation "Code" => List (RAMInstr numRegs)
local macro "Enc" s:term:max : term => `((b : ($s : Sig).Base) → ($s : Sig).den b → List Bool)

section UnaryDetTB

variable {S : Sig} {O : Ops S}

theorem unaryProPrePair_both {w B : Nat} {enc : Enc S} {o : O.Op} {io : InlineOp O o}
    (fin : Nat → Nat → Code) (lf : Nat) (hfl : ∀ dst oF, (fin dst oF).length = lf)
    (extra : (O.dom o).denote → Nat)
    (hDet : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
        [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} (p : RAMProgram numRegs)
        (dst room oF hb q0 fp hp f0 : Nat) (m0 : Nat → Nat) (v : (O.dom o).denote),
      2 ≤ room → BlockAt p oF (fin dst oF) → 0 < hb → fp + dst + room ≤ hb → hb ≤ hp →
      Fits w (hp + extra v) → Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1))) →
      (∃ g, DetB (spec := spec) w M p oF lf (ProPre fp hp m0 q0 f0) g
        (fun c c' => c'.queries = c.queries ∧ FinPost w enc (O.cod o) hb dst (extra v) (O.eval o v) c c') (extra v)) ∧
      BlockExitsTouched (spec := spec) w M p oF lf (ProPre fp hp m0 q0 f0) (fun _ => hp + extra v))
    (hio : io = ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lf), opReq, extra⟩ := by rfl) :
    io.OK w enc B ∧ InlineOp.OKT w enc B io := by
  subst hio
  have hOK : InlineOp.OK (O := O) (o := o) w enc B
      ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lf), opReq, extra⟩ :=
    fun M {_} a ga la ra Xa ⟨hlA, tA, hbA, okA⟩ =>
    ⟨fun offs dst oP => by simp only [codeUn, List.length_append, hlA, hfl],
     fun ρ => tA ρ + extra (a.eval ρ),
     fun ρ => by have := hbA ρ; simp only [Expr.cost, Nat.mul_add]; omega,
     fun p offs dst room oP hroom hblk => by
       simp only [opReq] at hroom; simp only [codeUn] at hblk
       refine ExprOK.unaryDet (.op o a) a offs dst room oP la lf tA (fun ρ => extra (a.eval ρ))
         (by omega) (okA p offs (dst + 1) (room - 1) oP (by omega) hblk.left) (fun _ h => h.1)
         fun ρ hb {ι} {spec} _ _ => det_lift _ _ fun q0 fp hp m0 f0
           ⟨_, ⟨_, hfp0, hhp0, hm0, _⟩, ⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ => by
           simp only [hfp0, hhp0, hm0] at hdr hbh hfit hR
           exact (hDet (spec := spec) p dst room (oP + la) hb q0 fp hp f0 m0 (a.eval ρ)
             (by omega) (blk_r la hblk (hlA offs (dst + 1) oP)) hb0 hdr hbh hfit hR).1⟩
  exact ⟨hOK, fun M _ a ga la ra Xa hA => GenOKT.of_genOK (hOK M a ga la ra Xa hA.toGenOK)
    (genTouched_un (.op o a) a (fun _ dst oF => fin dst oF) lf (fun ρ => extra (a.eval ρ))
      hA le_rfl (fun _ => by simp only [Expr.cost, Nat.mul_add]; omega) (fun _ h => h.1)
      fun p _ dst room oP hrf hblk ρ hb _ spec _ _ T c c' hpc
        ⟨⟨_, _, hb0, hdr, hbh, hfit, _⟩, _, hR⟩ hc' =>
        (hDet (spec := spec) p dst room (oP + la) hb c.queries
          (c.data.regs regFp) (c.data.regs regHp) (c.data.regs xF) c.data.mem (a.eval ρ)
          hrf hblk hb0 hdr hbh hfit hR).2 T c c' hpc ⟨rfl, rfl, rfl, rfl, rfl⟩ hc')⟩

theorem unaryProPreDetTB_both {w B : Nat} {enc : Enc S} {o : O.Op} {io : InlineOp O o}
    (fin : Nat → Nat → Code) (lf : Nat) (hfl : ∀ dst oF, (fin dst oF).length = lf)
    (extra : (O.dom o).denote → Nat)
    (hDet : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
        [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} (p : RAMProgram numRegs)
        (dst room oF hb q0 fp hp f0 : Nat) (m0 : Nat → Nat) (v : (O.dom o).denote),
      2 ≤ room → BlockAt p oF (fin dst oF) → 0 < hb → fp + dst + room ≤ hb → hb ≤ hp →
      Fits w (hp + extra v) → Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1))) →
      DetTB (spec := spec) w M p oF lf (ProPre fp hp m0 q0 f0)
        (fun c c' => c'.queries = c.queries ∧ FinPost w enc (O.cod o) hb dst (extra v) (O.eval o v) c c')
        (extra v) (fun _ => hp + extra v))
    (hio : io = ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lf), opReq, extra⟩ := by rfl) :
    io.OK w enc B ∧ InlineOp.OKT w enc B io :=
  unaryProPrePair_both fin lf hfl extra
    (fun p dst room oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR =>
      let h := hDet p dst room oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR
      ⟨detTB_toDetB h, detTB_toBlockExitsTouched h⟩) hio

theorem unaryDetTB_both {w B : Nat} {enc : Enc S} {o : O.Op} {io : InlineOp O o}
    (fin : Nat → Nat → Code) (lf : Nat) (hfl : ∀ dst oF, (fin dst oF).length = lf)
    (extra : (O.dom o).denote → Nat)
    (hDet : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
        [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} (p : RAMProgram numRegs)
        (dst room oF hb : Nat) (v : (O.dom o).denote), 2 ≤ room → BlockAt p oF (fin dst oF) →
      DetTB (spec := spec) w M p oF lf
        (fun c => (c.data.regs regFp + dst + room ≤ hb ∧ 0 < hb ∧ hb ≤ c.data.regs regHp ∧
            Fits w (c.data.regs regHp + extra v)) ∧
          Repr w enc hb (c.data.regs regHp) c.data.mem (O.dom o) v (c.data.mem (c.data.regs regFp + (dst + 1))))
        (fun c c' => c'.queries = c.queries ∧ FinPost w enc (O.cod o) hb dst (extra v) (O.eval o v) c c')
        (extra v) (fun c => c.data.regs regHp + extra v))
    (hio : io = ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lf), opReq, extra⟩ := by rfl) :
    io.OK w enc B ∧ InlineOp.OKT w enc B io :=
  unaryProPreDetTB_both fin lf hfl extra
    (fun p dst room oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR =>
      let ⟨g, hg⟩ := hDet p dst room oF hb v hrm hblk
      ⟨g, hg.mono' (fun _ ⟨_, hfp, hhp, hm, _⟩ => by rw [hfp, hhp, hm]; exact ⟨⟨hdr, hb0, hbh, hfit⟩, hR⟩)
        (fun _ _ ⟨_, _, hhp, _, _⟩ ⟨hq, htb⟩ => ⟨hq, by dsimp only at htb ⊢; rwa [hhp] at htb⟩) le_rfl⟩) hio

theorem unaryProPreTail_both {w B : Nat} {enc : Enc S} {o : O.Op} {io : InlineOp O o} {cb : S.Base}
    (hw : 0 < w) (hcod : O.cod o = .base cb) (fin : Nat → Nat → Code) (lf : Nat)
    (hfl : ∀ dst oF, (fin dst oF).length = lf) (extra : (O.dom o).denote → Nat)
    (out : (O.dom o).denote → List (BitVec 8))
    (hev : ∀ v, enc cb (castCodBase hcod (O.eval o v)) = BitCodec.encode (out v))
    (hout : ∀ v, 9 * (out v).length + 2 ≤ extra v)
    (hDet : ∀ {ι : Type} {spec : OracleSpec ι} [BitCodec spec.Domain]
        [BitCodec (Σ q : spec.Domain, spec.Range q)] {M : RAMMacros} (p : RAMProgram numRegs)
        (dst room oF hb q0 fp hp f0 : Nat) (m0 : Nat → Nat) (v : (O.dom o).denote),
      2 ≤ room → BlockAt p oF (fin dst oF) → 0 < hb → fp + dst + room ≤ hb → hb ≤ hp →
      Fits w (hp + extra v) → Repr w enc hb hp m0 (O.dom o) v (m0 (fp + (dst + 1))) →
      DetTB (spec := spec) w M p oF lf (ProPre fp hp m0 q0 f0)
        (fun _ c' => TailPost w fp hp hb dst m0 q0 (9 * (out v).length + 1) (BitCodec.encode (out v)) c')
        (extra v) (fun _ => hp + extra v))
    (hio : io = ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lf), opReq, extra⟩ := by rfl) :
    io.OK w enc B ∧ InlineOp.OKT w enc B io :=
  unaryProPreDetTB_both fin lf hfl extra
    (fun p dst room oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR =>
      let ⟨g, hg⟩ := hDet p dst room oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR
      ⟨g, hg.mono' (fun _ h => h) (fun _ _ hc ⟨hT, htb⟩ =>
        ⟨finPost_of_tail hcod (O.eval o v) (hev v) (enc_len (out v)) hw
          (by have := hout v; omega) hb0 hbh (fits_mono hfit (by have := hout v; omega)) hc hT, htb⟩) le_rfl⟩) hio

theorem singleTbl_OKT {w B : Nat} {enc : Enc S} {tbl : InlineTbl O} {o₀ : O.Op} {op₀ : InlineOp O o₀}
    (hsupp : ∀ o io, tbl o = some io → ∃ h : o = o₀, h ▸ io = op₀)
    (hok : InlineOp.OKT w enc B op₀) : InlineTbl.OKT w enc B tbl := fun o io h => by
  obtain ⟨rfl, rfl⟩ := hsupp o io h; exact hok

theorem singleTbl_bnd_un {tbl : InlineTbl O} {o₀ : O.Op} {fin : Nat → Nat → Code} {lf : Nat}
    {extra : (O.dom o₀).denote → Nat} {X : (o : O.Op) → (O.dom o).denote → Nat} {R L N W0 : Nat}
    {W : O.Op → Nat}
    (hsupp : ∀ o io, tbl o = some io →
      ∃ h : o = o₀, h ▸ io = ⟨fun ga la => codeUn ga la (fun _ dst oF => fin dst oF), (· + lf), opReq, extra⟩)
    (hx : ∀ v, extra v ≤ X o₀ v) (hR : 2 ≤ R) (hL : lf ≤ L) (hW0 : W0 ≤ W o₀)
    (hfl : ∀ dst oF, (fin dst oF).length = lf)
    (hws : ∀ dst oF, dst + 2 ≤ N → oF + lf ≤ N → wideSum N (fin dst oF) ≤ W0) :
    TblBnd tbl X R L N W :=
  singleTbl_bnd hsupp hx (fun _ => by show max 2 (_ + 1) ≤ _; omega)
    (fun _ => by show _ + lf ≤ _ + L; omega)
    (fun _ _ _ _ hA => genW_mono_L
      (genW_un (rf := 2) hA (fun _ dst oF hd ho => ⟨hfl dst oF, hws dst oF hd ho⟩) le_rfl) (by omega))

end UnaryDetTB

section SharedPure

theorem nat_xor_eq_zero_iff {a b : Nat} : (a ^^^ b) = 0 ↔ a = b :=
  ⟨fun h => Nat.eq_of_testBit_eq fun i => by simpa [Nat.testBit_xor] using congrArg (·.testBit i) h,
   by rintro rfl; exact Nat.eq_of_testBit_eq fun i => by simp⟩

theorem vspec_unique {n : Nat} {a b : List (BitVec 8)} (ha : VSpec n a) (hb : VSpec n b) : a = b := by
  have hlen : a.length = b.length := by
    have := ha.len_pos; have := hb.len_pos; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have := ha.last_lt; have := hb.cont_ge (a.length - 1) (by omega); omega
    · have := hb.last_lt; have := ha.cont_ge (b.length - 1) (by omega); omega
  exact List.ext_getElem hlen fun j hj1 _ => BitVec.eq_of_toNat_eq (by rw [ha.bytes j hj1, hb.bytes j _])

theorem vspec_singleton {n : Nat} (hn : n < 128) : VSpec n [BitVec.ofNat 8 n] :=
  ⟨by simp, fun j hj => by
      obtain rfl : j = 0 := by simp at hj; omega
      simp [vbyte, Nat.mod_eq_of_lt (by omega : n < 256), Nat.div_eq_of_lt hn]; omega,
   by simp [hn], fun _ hi => by simp at hi⟩

theorem vspec_cons {n : Nat} {b : BitVec 8} {tl : List (BitVec 8)} (hge : 128 ≤ n)
    (hb : b.toNat = n % 128 + 128) (htl : VSpec (n / 128) tl) : VSpec n (b :: tl) := by
  have hm : tl.length = (tl.length - 1) + 1 := by have := htl.len_pos; omega
  refine ⟨by simp, fun j hj => ?_, ?_, fun i hi => ?_⟩
  · rcases j with _ | j
    · simp only [List.getElem_cons_zero, hb, vbyte, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.pow_one]; omega
    · rw [List.getElem_cons_succ, ← vbyte_succ]; exact htl.bytes j (by simp at hj; omega)
  · simp only [List.length_cons, Nat.add_sub_cancel]
    have hlast := htl.last_lt; rw [hm] at hlast ⊢; rwa [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
  · rcases i with _ | i
    · simpa using hge
    · rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]; exact htl.cont_ge i (by simp at hi; omega)

theorem vspec_len_pow {k n : Nat} {vs : List (BitVec 8)} (hv : VSpec n vs) (hk : 1 ≤ k)
    (hn : n < 128 ^ k) : vs.length ≤ k := by
  by_contra hgt
  have h1 := hv.cont_ge (k - 1) (by omega)
  have h2 : 128 ^ k = 128 ^ (k - 1) * 128 := by rw [← Nat.pow_succ]; congr 1; omega
  have h3 : n / 128 ^ (k - 1) < 128 := Nat.div_lt_of_lt_mul (by rwa [← h2]); omega

theorem vspec_len_u32 {n : Nat} {vs : List (BitVec 8)} (hv : VSpec n vs) (h : n < 2 ^ 32) :
    vs.length ≤ 5 := vspec_len_pow hv (by decide) (lt_trans h (by decide))

theorem two_pow_add_gt (a b k : Nat) (h0 : b < 2 ^ k) (hstep : a ≤ 2 ^ k) :
    ∀ x : Nat, a * x + b < 2 ^ (x + k)
  | 0 => by simpa using h0
  | x + 1 => by
      have ih := two_pow_add_gt a b k h0 hstep x
      have hp : 2 ^ k ≤ 2 ^ (x + k) := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.mul_add, Nat.mul_one, show x + 1 + k = (x + k) + 1 by omega, Nat.pow_succ]; omega

theorem bits_capK_le (w n k : Nat) (hk : 1 ≤ k) (h : n < 2 ^ k) : bits (capK w n) ≤ k := by
  set C := capK w n; have hlt : C < 2 ^ k := lt_of_le_of_lt (Nat.min_le_left n (2 ^ w - 1)) h
  unfold bits; rcases Nat.eq_zero_or_pos C with h0 | hpos
  · simp [h0, hk]
  · have := Nat.log_lt_of_lt_pow (b := 2) (by omega : C ≠ 0) hlt; omega

theorem finPost_of_join {S : Sig} {w : Nat} {enc : Enc S} {t : Ty S} {cb : S.Base}
    (h : t = .base cb) (v : t.denote) {fp hp hb dst q0 f0 L k : Nat} {m0 : Nat → Nat}
    {bs : List Bool} {c c' : Cfg} (hbs : enc cb (castCodBase h v) = bs) (hL : bs.length = L)
    (hw : 0 < w) (hk : L + 13 ≤ k) (hfL : Fits w L) (hc : ProPre fp hp m0 q0 f0 c)
    (hJ : c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ c'.data.regs regHp = (hp + 12) + 1 + wordsFor w L ∧
      (∀ x, x < hp → x ≠ fp + dst → c'.data.mem x = m0 x) ∧ c'.data.mem (fp + dst) = hp + 12 ∧
      BlobAt w c'.data.mem hb (c'.data.regs regHp) (hp + 12) bs) :
    c'.queries = c.queries ∧ FinPost w enc t hb dst k v c c' := by
  obtain ⟨hq, hfp, hhp, hm, _⟩ := hc; obtain ⟨hq', hfp', hhp', hmem, hdst, hblob⟩ := hJ
  have hWl := wordsFor_le_self (w := w) (L := L) hw; cases h; dsimp only [castCodBase] at hbs
  refine ⟨by rw [hq', hq], by rw [hfp', hfp], by rw [hhp', hhp]; omega, by rw [hhp', hhp]; omega,
    fun a ha hne => by rw [hm]; rw [hhp] at ha; rw [hfp] at hne; exact hmem a ha hne, ?_⟩
  show 0 < _ ∧ Fits w _ ∧ BlobAt w _ hb _ _ _; rw [hfp, hdst, hbs]; exact ⟨by omega, hL ▸ hfL, hblob⟩

theorem sb_slice_eq {w : Nat} (hw0 : 0 < w) {m0 : Nat → Nat} {hb hp x pos : Nat}
    {bs slice : List (BitVec 8)} (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    {i : Nat} (hi : i < 9 * slice.length) :
    sb w m0 (x + 1) (9 * pos + i) = (BitCodec.encode slice).getD i false := by
  rw [sb_blob_fl hw0 hBlob (9 * pos + i) (by omega), ← gD_drop, ← fl_drop,
    ← gD_take (n := 9 * slice.length) hi, ← fl_take, hslice, ← enc_gD_fl slice hi]

theorem optBytesSlice_post {ℓ : Nat} {Pt : Type} [BitCodec Pt]
    {w hb dst fp hp x pos q0 X : Nat} {m0 m1 : Nat → Nat} {bs slice : List (BitVec 8)}
    {res : Option (List (BitVec 8))} {c' : Cfg} (hw0 : 0 < w)
    (hres : res = some slice) (hdst : fp + dst < hb) (hbh : hb ≤ hp)
    (hX : 9 * slice.length + 3 ≤ X) (hfit : Fits w (hp + X))
    (hBlob : BlobAt w m0 hb hp x (BitCodec.encode bs))
    (hle : pos + slice.length ≤ bs.length) (hslice : (bs.drop pos).take slice.length = slice)
    (hsrc : ∀ i, i < 9 * pos + 9 * slice.length → x + 1 + i / w < hp)
    (hq : c'.queries = q0) (hF : c'.data.regs regFp = fp)
    (hH : c'.data.regs regHp = (hp + 1) + 1 + wordsFor w (9 * slice.length + 1))
    (hm : c'.data.mem = Function.update m1 (fp + dst) hp)
    (hlow1 : ∀ z, z < hp + 1 → m1 z = Function.update m0 hp (hp + 1) z)
    (hhd1 : m1 (hp + 1) = 9 * slice.length + 1)
    (hbits1 : ∀ i, i < 0 + 9 * slice.length →
      sb w m1 ((hp + 1) + 1) i =
        if i < 0 then false else sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 * pos + (i - 0)))
    (hinv1 : m1 ((hp + 1) + 1 + (0 + 9 * slice.length) / w) < 2 ^ ((0 + 9 * slice.length) % w)) :
    c'.queries = q0 ∧ c'.data.regs regFp = fp ∧ hp ≤ c'.data.regs regHp ∧
    c'.data.regs regHp ≤ hp + X ∧ (∀ a, a < hp → a ≠ fp + dst → c'.data.mem a = m0 a) ∧
    Repr (S := atomicSig ℓ Pt) w (@sEnc (atomicSig ℓ Pt) _) hb (c'.data.regs regHp) c'.data.mem
      (.opt (.base (.bytes 32))) res (c'.data.mem (fp + dst)) := by
  have hWl := wordsFor_le_self (w := w) (L := 9 * slice.length + 1) hw0
  have hLb : (BitCodec.encode slice).length = 9 * slice.length + 1 := enc_len slice
  refine ⟨hq, hF, by rw [hH]; omega, by rw [hH]; omega,
    fun a ha hne => by rw [hm, Function.update_of_ne hne, hlow1 a (by omega), Function.update_of_ne (by omega)], ?_⟩
  rw [hres, hH, hm, Function.update_self]; refine ⟨by omega, hbh, by omega, ?_⟩
  rw [Function.update_of_ne (by omega), hlow1 hp (by omega), Function.update_self]
  have hEnc : @sEnc (atomicSig ℓ Pt) _ (.bytes 32) slice = BitCodec.encode slice := rfl
  simp only [Interface.Repr, hEnc]
  refine ⟨by omega, hLb.symm ▸ fits_mono hfit (by omega),
    by rw [Function.update_of_ne (by omega), hhd1, hLb], by omega, by rw [hLb], ?_⟩
  rw [unpackWords_eq_iff_sb hw0]; intro i hi; rw [hLb] at hi
  have hsbm : sb w (Function.update m1 (fp + dst) hp) ((hp + 1) + 1) i = sb w m1 ((hp + 1) + 1) i := by
    unfold sb; rw [Function.update_of_ne (by have := Nat.zero_le (i / w); omega)]
  rw [hsbm, show (BitCodec.encode slice)[i]'(hLb.symm ▸ hi) = (BitCodec.encode slice).getD i false by
    simp [List.getD, List.getElem?_eq_getElem (hLb.symm ▸ hi)]]
  by_cases hi9 : i < 9 * slice.length
  · have hb1 := hbits1 i (by omega); beta_reduce at hb1
    rw [hb1, ite_eq_right (Nat.not_lt_zero i), Nat.sub_zero,
      show sb w (Function.update m0 hp (hp + 1)) (x + 1) (9 * pos + i) = sb w m0 (x + 1) (9 * pos + i) by
        unfold sb; rw [Function.update_of_ne (by have := hsrc (9 * pos + i) (by omega); omega)],
      sb_slice_eq hw0 hBlob hle hslice hi9]
  · obtain rfl : i = 9 * slice.length := by omega
    rw [enc_gD_last slice]; unfold sb; rw [Nat.zero_add] at hinv1; exact testBit_false_of_lt_pow hinv1 le_rfl

end SharedPure

end Computational.Proofs.WordRAM.Compile.CompileRegimeInline
