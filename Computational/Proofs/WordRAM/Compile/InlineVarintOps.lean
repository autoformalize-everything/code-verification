/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Templates.Varint -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.InlineBytesOps -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Touched.Basic -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompileRegimeInline

/-! # Inline protobuf varint entry (lane L1c) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.InlineVarintOps

open _root_.MainSecurity (BitCodec)
open _root_.ReductionDsl (Sig Ty Ops AtomicPureOp atomicSig atomicPureOps bits)
open CryptoVerification.E2E (ofU8)
open Interface (Repr)
open ExprCompile (Gen codeUn)
open CodeSize (wideSum)
open MacroWord.Nav (fits_mono)
open MacroExt (opReq)
open MacroWord.Ser (sEnc)
open InlineOps (InlineOp InlineTbl)
open InlineTblBnd (TblBnd)
open InlineWordOps (encode_ofU8)
open InlineConvOps (castCodBase)
open InlineBytesOps (finPost_of_tail)
open Templates.ConvFin (frameF frameF_length encode_bytes_frameF)
open Templates.Varint (vbyte vF vExtra varFin varFin_length varFin_det varFin_exitsTouched)
open Templates.WrapPreKey (VSpec)
open Touched.Basic (InlineOp.OKT InlineTbl.OKT)
open AutoCompileMiscInline (singleTbl_OK)
open CompileRegimeInline (unaryProPrePair_both singleTbl_OKT singleTbl_bnd_un
  vspec_singleton vspec_cons)

theorem vbyte_succ (n j : Nat) : vbyte n (j + 1) = vbyte (n / 128) j :=
  (Templates.Varint.vbyte_succ n j).symm

@[expose] def VFacts (l : List UInt8) (n : Nat) : Prop :=
  (∀ j (hj : j < l.length), (l[j]'hj).toNat = vbyte n j) ∧ 1 ≤ l.length ∧
    n / 128 ^ (l.length - 1) < 128 ∧ ∀ i, i + 1 < l.length → 128 ≤ n / 128 ^ i

private theorem pbVarint_go_vspec : ∀ (f n : Nat), n ≤ f →
    VSpec n (ofU8 (SignalPqxdh.pbVarint.go f n))
  | 0, n, hn => by
      obtain rfl : n = 0 := by omega
      simpa [SignalPqxdh.pbVarint.go, ofU8] using vspec_singleton (by decide : 0 < 128)
  | f + 1, n, hn => by
      simp only [SignalPqxdh.pbVarint.go]; split
      · rename_i hlt
        have hbv : (n.toUInt8).toBitVec = BitVec.ofNat 8 n := rfl
        simpa [ofU8, hbv] using vspec_singleton hlt
      · rename_i hge
        exact vspec_cons (by omega)
          (by simp [Nat.toUInt8]; omega)
          (pbVarint_go_vspec f (n / 128) (by omega))

theorem pbVarint_facts (n : Nat) : VFacts (SignalPqxdh.pbVarint n) n := by
  have h : VSpec n (ofU8 (SignalPqxdh.pbVarint n)) := pbVarint_go_vspec n n le_rfl
  have hl : (ofU8 (SignalPqxdh.pbVarint n)).length = (SignalPqxdh.pbVarint n).length := by
    simp [ofU8]
  exact ⟨fun j hj => by simpa [ofU8] using h.bytes j (hl.symm ▸ hj),
    hl ▸ h.len_pos, hl ▸ h.last_lt, fun i hi => h.cont_ge i (hl.symm ▸ hi)⟩

theorem encode_pbVarint (n : Nat) :
    BitCodec.encode (SignalPqxdh.pbVarint n) = frameF (SignalPqxdh.pbVarint n).length (vF n) := by
  obtain ⟨hb, -⟩ := pbVarint_facts n; rw [← encode_ofU8]
  simpa [ofU8] using encode_bytes_frameF (ofU8 (SignalPqxdh.pbVarint n)) (vF n) fun j hj i hi => by
    have hj' : j < (SignalPqxdh.pbVarint n).length := by simpa [ofU8] using hj
    simp only [ofU8, List.getElem_map, vF, show (8 * j + i) / 8 = j by omega,
      show (8 * j + i) % 8 = i by omega, ← hb j hj']; rfl

section Generic

variable {S : Sig} {O : Ops S}

@[expose] def castNat {ta : Ty S} (h : ta = .nat) (v : ta.denote) : Nat := by cases h; exact v

structure VarSpec (enc : (b : S.Base) → S.den b → List Bool) (o : O.Op) where
  c : S.Base
  hdom : O.dom o = .nat
  hcod : O.cod o = .base c
  len : Nat → Nat
  facts : ∀ n, 1 ≤ len n ∧ n / 128 ^ (len n - 1) < 128 ∧ ∀ i, i + 1 < len n → 128 ≤ n / 128 ^ i
  eval_eq : ∀ v, enc c (castCodBase hcod (O.eval o v)) =
    frameF (len (castNat hdom v)) (vF (castNat hdom v))

@[expose] def codeVar (w : Nat) (ga : Gen) (la : Nat) : Gen :=
  codeUn ga la (fun _ dst oF => varFin w dst oF)

@[expose] def varOp (w : Nat) {enc : (b : S.Base) → S.den b → List Bool}
    {o : O.Op} (sp : VarSpec enc o) : InlineOp O o where
  code := codeVar w; len := (· + 56); req := opReq; x v := vExtra (sp.len (castNat sp.hdom v))

private theorem repr_cast_nat {w hb hp : Nat} {enc : (b : S.Base) → S.den b → List Bool}
    {m : Nat → Nat} {ta : Ty S} (h : ta = .nat) (v : ta.denote) (x : Nat) :
    Repr w enc hb hp m ta v x ↔ x = castNat h v ∧ MainSecurity.Fits w (castNat h v) := by
  cases h; rfl

private theorem varOp_both (w B : Nat) (hw : 16 ≤ w)
    {enc : (b : S.Base) → S.den b → List Bool} {o : O.Op} (sp : VarSpec enc o) :
    (varOp w sp).OK w enc B ∧ InlineOp.OKT w enc B (varOp w sp) :=
  unaryProPrePair_both (varFin w) 56 (varFin_length w)
    (fun v => vExtra (sp.len (castNat sp.hdom v)))
    fun {_} {spec} _ _ {M} _ dst _ oF hb q0 fp hp f0 m0 v hrm hblk hb0 hdr hbh hfit hR => by
      obtain ⟨hx, hfn⟩ := (repr_cast_nat sp.hdom v _).mp hR
      obtain ⟨h1, h2, h3⟩ := sp.facts (castNat sp.hdom v)
      have ⟨g, hg⟩ := varFin_det (spec := spec) (M := M) dst oF hblk fp hp hb (castNat sp.hdom v)
        (sp.len (castNat sp.hdom v)) m0 q0 f0 hw hx hfn h1 h2 h3 (by omega) hbh hfit
      have hfit' := hfit; unfold vExtra at hfit'
      exact ⟨⟨g, hg.mono' (fun _ h => h)
        (fun _ _ hc hT => finPost_of_tail sp.hcod _ (sp.eval_eq v) (frameF_length _ _) (by omega)
          (by unfold vExtra; omega) hb0 hbh (fits_mono hfit' (by omega)) hc hT) le_rfl⟩,
        varFin_exitsTouched (spec := spec) (M := M) dst oF hblk fp hp hb (castNat sp.hdom v)
          (sp.len (castNat sp.hdom v)) m0 q0 f0 hw hx hfn h1 h2 h3 (by omega) hbh hfit⟩

end Generic

section Table

set_option linter.unusedSimpArgs false in
private theorem wideSum_varFin {N w dst oF : Nat} (hN : 15 ≤ N) (hwN : w ≤ N) (hd : dst ≤ N)
    (ho : oF + 56 ≤ N) : wideSum N (varFin w dst oF) ≤ 22 := by widesum_auto

variable (ℓ : Nat) (Pt : Type) [BitCodec Pt]

@[expose] def pbVarintSpec :
    VarSpec (O := atomicPureOps ℓ Pt) (@sEnc (atomicSig ℓ Pt) _) .pbVarint where
  c := .pbytes 10; hdom := rfl; hcod := rfl; len n := (SignalPqxdh.pbVarint n).length
  facts n := (pbVarint_facts n).2; eval_eq := encode_pbVarint

@[expose] def atomicVarintTbl (w : Nat) : InlineTbl (atomicPureOps ℓ Pt)
  | .pbVarint => some (varOp w (pbVarintSpec ℓ Pt))
  | _ => none

private theorem atomicVarintTbl_supp (w : Nat) (o : AtomicPureOp)
    (io : InlineOp (atomicPureOps ℓ Pt) o) (h : atomicVarintTbl ℓ Pt w o = some io) :
    ∃ heq : o = .pbVarint, heq ▸ io = varOp w (pbVarintSpec ℓ Pt) := by
  cases o with | pbVarint => cases h; exact ⟨rfl, rfl⟩ | _ => cases h

theorem atomicVarintTbl_OK (w B : Nat) (hw : 16 ≤ w) :
    (atomicVarintTbl ℓ Pt w).OK w (@sEnc (atomicSig ℓ Pt) _) B :=
  singleTbl_OK (atomicVarintTbl_supp ℓ Pt w) (varOp_both w B hw _).1

theorem atomicVarintTbl_OKT (w B : Nat) (hw : 16 ≤ w) :
    InlineTbl.OKT w (@sEnc (atomicSig ℓ Pt) _) B (atomicVarintTbl ℓ Pt w) :=
  singleTbl_OKT (atomicVarintTbl_supp ℓ Pt w) (varOp_both w B hw _).2

theorem atomicVarintTbl_covers_pbVarint (w : Nat) :
    (atomicVarintTbl ℓ Pt w).Covers .pbVarint := Option.some_ne_none _

theorem atomicVarintTbl_bnd (w : Nat) {N : Nat} (hN : 15 ≤ N) (hwN : w ≤ N)
    (s : (o : AtomicPureOp) → ((atomicPureOps ℓ Pt).dom o).denote → Nat)
    (hs : ∀ o v, (atomicVarintTbl ℓ Pt w o).isSome = true → (atomicPureOps ℓ Pt).ioW o v ≤ s o v) :
    TblBnd (atomicVarintTbl ℓ Pt w)
      (fun o v => 1377 * (atomicPureOps ℓ Pt).cost o + 1377 * s o v) 7 56 N (fun _ => 22) :=
  singleTbl_bnd_un (atomicVarintTbl_supp ℓ Pt w)
    (fun v => by
      have hio : bits v / 256 + 1 + ((SignalPqxdh.pbVarint v).length + 31) / 32 + 1 ≤
          s .pbVarint v := hs .pbVarint v rfl
      show 32 * (SignalPqxdh.pbVarint v).length + 23 ≤ 1377 * 10 + 1377 * s _ v; omega)
    (by omega) le_rfl le_rfl (varFin_length w)
    (fun _ _ hd ho => wideSum_varFin hN hwN (by omega) ho)

end Table

end Computational.Proofs.WordRAM.Compile.InlineVarintOps
