/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExtAssembleC  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryCodec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.MacroExtDet  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompXBExactV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSingleStage  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqBlobOps  -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.CostAlg.CompSitesV  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.PqSitesBudget  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.DslWordCodecProofs
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Tight PQ query code, `QueryTight` wrappers, and guard-only `CompXBExactV` (`PqQueryTight`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.PqQueryTight

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits packBits wordBits)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface SigCodec wordSigmaCodec wordAnsCodec)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Repr wireSpec AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.SpecG (AGuardOK AnsBits)
open Computational.Proofs.WordRAM.Compile.Codec (SerFPost DesFOK)
open Computational.Proofs.WordRAM.Compile.QueryG (regQ codeQuery qEnc aEnc)
open Computational.Proofs.WordRAM.Compile.QueryCodec (NoNatTbl looseWordEnc_length SerKeep DesKeep
  serWrapTagCode serWrapTagCode_length SerWrapTagOut ValFlat desWrapCode desWrapCode_length
  DesValFlatIn SerI.toSerFHOK_tag_gen desValFlat_toDesFOK_gen)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc serCode serSz serCode_length
  serLen serTime)
open Computational.Proofs.WordRAM.Compile.MacroWord.Des (desCode)
open Computational.Proofs.WordRAM.Compile.MacroWord.DesComp (desSz desCode_length)
open Computational.Proofs.WordRAM.Compile.MacroWord.OpIface (serFlat)
open Computational.Proofs.WordRAM.DslBitCodecProofs (tyFlat tyNodes)
open Computational.Proofs.WordRAM.DslWordCodecProofs (packBits_length wordBits_length
  flatMap_wordBits_length wordSigma_decode_loose wFits_of_valFitsW)
open GsuppFiniteA (fsWordA)
open UnifSamp (wordCap)
open PqQueryCodes (capTag capTag_of_le pqLenGuardBlk pqLenGuardBlk_length
  pqLenGuardOK fsWordA_valFits wordCap_lt_two_pow)

/-! ## 1. Tight query tag code and `QueryTight` structures -/

open Classical in
@[expose] def _root_.Computational.Proofs.WordRAM.Compile.QueryTight.AGuardTagOK
    {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    (w : Nat) (M : RAMMacros) (A : AnsPred I)
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (g : I.Tag) (p : RAMProgram numRegs) (o len : Nat) (qlen out outLen : Fin numRegs)
    (tG : Nat → Nat) : Prop :=
  ∀ (x : (I.dom g).denote) (y : (I.cod g).denote) {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)],
  ∃ gG : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len
      (fun c => AnsBits w out outLen c (aEnc I g x y) ∧ c.data.regs qlen = (qEnc I g x).length)
      (fun c c' => c' = gG c ∧ c'.queries = c.queries ∧ c'.data.mem = c.data.mem ∧
        c'.data.regs regFp = c.data.regs regFp ∧ c'.data.regs regHp = c.data.regs regHp ∧
        c'.data.regs out = c.data.regs out ∧ c'.data.regs outLen = c.data.regs outLen ∧
        c'.data.regs qlen = c.data.regs qlen)
      (tG (aEnc I g x y).length) (fun c => pure (if A g x y then some (gG c) else none))

theorem _root_.Computational.Proofs.WordRAM.Compile.QueryTight.AGuardOK.atTag
    {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
    {w : Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {p : RAMProgram numRegs} {o len : Nat} {qlen out outLen : Fin numRegs} {tG : Nat → Nat}
    (h : AGuardOK w M A p o len qlen out outLen tG) (g : I.Tag) :
    _root_.Computational.Proofs.WordRAM.Compile.QueryTight.AGuardTagOK w M A g p o len qlen out outLen tG := h g

@[expose] def SerFHPre {S : Sig} (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (hb : Nat)
    (src cur : Fin numRegs) (hS : Nat) (t : Ty S) (v : t.denote) (c : RAMCfg numRegs) : Prop :=
  Repr w enc hb (c.data.regs regHp) c.data.mem t v (c.data.regs src) ∧
  c.data.regs regHp ≤ c.data.regs cur ∧ Fits w (c.data.regs cur + hS)

@[expose] def SerFHOK {S : Sig} {ι : Type} {spec : OracleSpec ι}
    [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (src cur lenR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (hS tS : t.denote → Nat)
    (Out : Nat → List Nat → t.denote → Prop) : Prop :=
  ∀ v : t.denote, ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (SerFHPre w enc hb src cur (hS v) t v)
      (SerFPost cur lenR Keep (hS v) Out v) (tS v) (fun c => pure (some (g c)))

@[expose] def desValFlatTDW {S : Sig} (w : Nat) (t : Ty S) (n : Nat) : Nat :=
  tyNodes t * (2 * tyNodes t + 28) + 7 * (n / w) + 10

structure _root_.Computational.Proofs.WordRAM.Compile.QueryTight.QueryTagCodeTight
    {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) (g : I.Tag) where
  serC : Nat → List (RAMInstr numRegs)
  guardC : Nat → List (RAMInstr numRegs)
  desC : Nat → List (RAMInstr numRegs)
  lS : Nat
  lG : Nat
  lD : Nat
  hS : (I.dom g).denote → Nat
  tS : (I.dom g).denote → Nat
  L : (I.dom g).denote → Nat
  tG : Nat → Nat
  tD : Nat → Nat

open _root_.Computational.Proofs.WordRAM.Compile.QueryTight (AGuardTagOK QueryTagCodeTight)

@[expose] def _root_.Computational.Proofs.WordRAM.Compile.QueryTight.QueryCode.ofTagCodeTight
    {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (w : Nat) (qi : (g : I.Tag) → QueryTagCodeTight I g) : QueryCode I where
  gQ g := codeQuery (qi g).serC (qi g).guardC (qi g).desC (qi g).lS (qi g).lG
  lQ g := (qi g).lS + (qi g).lG + (qi g).lD + 12
  rQ _ := 1
  XQ g x := (qi g).tS x + (qi g).L x + 2 * ((qi g).L x / w) +
    (qi g).tG ((qi g).L x) + (qi g).tD ((qi g).L x) + 14

structure _root_.Computational.Proofs.WordRAM.Compile.QueryTight.QueryTagOKTight
    {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (g : I.Tag) (q : QueryTagCodeTight I g) : Prop where
  hlS : ∀ o, (q.serC o).length = q.lS
  hlG : ∀ o, (q.guardC o).length = q.lG
  hlD : ∀ o, (q.desC o).length = q.lD
  ser_ok : ∃ (KeepS : Fin numRegs → Prop) (OutS : Nat → List Nat → (I.dom g).denote → Prop),
    KeepS regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.serC o) →
      SerFHOK (spec := wireSpec I) w M enc p o q.lS hb regX regC regQ KeepS (I.dom g)
        q.hS q.tS OutS) ∧
    (∀ n ws x, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
  guard_ok : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (q.guardC o) →
    AGuardTagOK w M A g p o q.lG regQ regC regT q.tG
  des_ok : ∃ (KeepD : Fin numRegs → Prop) (In : List Bool → (I.cod g).denote → Prop),
    KeepD regFp ∧
    (∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (q.desC o) →
      DesFOK (spec := wireSpec I) w M enc p o q.lD hb regC regT regX KeepD (I.cod g) q.tD In) ∧
    (∀ x y, A g x y → ∃ bs, In bs y ∧
      packBits w (aEnc I g x y) = packBits w (qEnc I g x) ++ packBits w bs ∧
      (aEnc I g x y).length = (qEnc I g x).length + bs.length)
  hS_le : ∀ x, q.hS x ≤ q.L x
  q_le : ∀ x, (qEnc I g x).length ≤ q.L x
  len_le : ∀ x y, A g x y → (aEnc I g x y).length ≤ q.L x
  mono_tG : Monotone q.tG
  mono_tD : Monotone q.tD

open _root_.Computational.Proofs.WordRAM.Compile.QueryTight (QueryTagOKTight)

/-! ## 3. Flat-domain / `ValFlat`-codomain tight query instance -/

section ValFlatTight

variable {S : Sig} [SigCodec S] {ι : Type} {T : OracleSpec ι}

private theorem packBits_flatMap_mod {W : Nat} (hW : 0 < W) (ws : List Nat) :
    packBits W (ws.flatMap (wordBits W)) = ws.map (· % 2 ^ W) := by
  have heq : (ws.map (· % 2 ^ W)).flatMap (wordBits W) = ws.flatMap (wordBits W) := by
    rw [List.flatMap_map]; congr 1; funext x
    refine List.ext_getElem (by simp [wordBits]) fun _ _ _ => by simp [wordBits, Nat.testBit_mod_two_pow]
  rw [← heq]
  exact DslWordCodecProofs.packBits_flatMap hW _ fun _ hy => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy; exact Nat.mod_lt x (Nat.two_pow_pos W)

private theorem serLen_eq_wordEnc_length {w : Nat} (hw : 0 < w) :
    ∀ (t : Ty S), NoNatTbl t → tyFlat t → ∀ x : t.denote, serLen w t x = (t.wordEnc w x).length
  | .base _, _, _, x => by
      simp only [serLen, sEnc, ReductionDsl.Ty.wordEnc, List.length_cons, packBits_length hw]; bound_solve
  | .unit, _, _, _ | .opt _, _, _, none => rfl
  | .bool, _, _, b => by cases b <;> rfl
  | .nat, hno, _, _ | .tbl _, hno, _, _ => hno.elim
  | .list _, _, ht, _ => ht.elim
  | .opt t, hno, ht, some a => by
      have := serLen_eq_wordEnc_length hw t hno ht a
      simp only [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons, this]; bound_solve
  | .prod t u, hno, ht, x => by
      simp [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, serLen_eq_wordEnc_length hw t hno.1 ht.1 x.1,
        serLen_eq_wordEnc_length hw u hno.2 ht.2 x.2]
  | .sum t _, hno, ht, .inl a => by
      have := serLen_eq_wordEnc_length hw t hno.1 ht.1 a
      simp only [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons, this]; bound_solve
  | .sum _ u, hno, ht, .inr b => by
      have := serLen_eq_wordEnc_length hw u hno.2 ht.2 b
      simp only [serLen, Ty.wordEnc, ReductionDsl.Ty.wordEnc, List.length_cons, this]; bound_solve

private theorem valFlatQuery_qLen {I : Iface S T} (w : Nat) (tagEnc : I.Tag → Nat)
    (tagDec : Nat → Option I.Tag) (g : I.Tag) (x : (I.dom g).denote) :
    (@BitCodec.encode _ (wordSigmaCodec w I.dom tagEnc tagDec) ⟨g, x⟩).length =
      (1 + ((I.dom g).wordEnc (max w 1) x).length) * max w 1 := by
  change (wordBits (max w 1) (tagEnc g) ++
    ((I.dom g).wordEnc (max w 1) x).flatMap (wordBits (max w 1))).length = _
  rw [List.length_append, wordBits_length, flatMap_wordBits_length]; nat_ring

private theorem valFlatQuery_hOut {I : Iface S T} {w : Nat} (hw : 0 < w)
    (hS_law : DslBitCodecProofs.SigCodec.Lawful S) (tagEnc : I.Tag → Nat)
    (tagDec : Nat → Option I.Tag) (g : I.Tag) (htagDec : tagDec (tagEnc g) = some g)
    (htagFit : Fits w (tagEnc g)) (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g)) :
    let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
    ∀ n wsFull x, SerWrapTagOut w (tagEnc g) (serFlat w hw (I.dom g) hdomFlat) n wsFull x →
      wsFull.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((wsFull.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest) := by
  intro _; have hmax : max w 1 = w := Nat.max_eq_left hw
  rintro n wsFull x ⟨ws, rfl, hl, -, hn, hvf⟩
  have hwlen := looseWordEnc_length hw (I.dom g) hdomNo x ws hl
  have heQ : qEnc I g x = (tagEnc g :: (I.dom g).wordEnc w x).flatMap (wordBits w) := by
    change wordBits (max w 1) (tagEnc g) ++ ((I.dom g).wordEnc (max w 1) x).flatMap (wordBits (max w 1)) = _
    rw [hmax, List.flatMap_cons]
  have hpkQ : (packBits w (qEnc I g x)).length = 1 + ((I.dom g).wordEnc w x).length := by
    rw [heQ, packBits_flatMap_mod hw, List.length_map]; simp; bound_solve
  have helenQ : (qEnc I g x).length = (1 + ((I.dom g).wordEnc w x).length) * w := by
    rw [heQ, flatMap_wordBits_length]; simp only [List.length_cons]; nat_ring
  have hwsL : (tagEnc g :: ws).length = 1 + ((I.dom g).wordEnc w x).length := by simp [hwlen]; bound_solve
  refine ⟨by rw [hwsL, hpkQ], by rw [hn, hwsL, helenQ], ⟨[], ?_⟩⟩
  have hfl : ((tagEnc g :: ws).flatMap (wordBits w)).length = n := by
    rw [flatMap_wordBits_length, hn]
  rw [List.take_of_length_le hfl.le, show (tagEnc g :: ws).flatMap (wordBits w) =
    wordBits (max w 1) (tagEnc g) ++ ws.flatMap (wordBits (max w 1)) ++ [] by
    rw [List.append_nil, hmax, List.flatMap_cons]]
  exact wordSigma_decode_loose w hS_law I.dom tagEnc tagDec g x ws [] htagDec
    (hmax.symm ▸ htagFit) hdomNo.noTbl (hmax.symm ▸ wFits_of_valFitsW hw (I.dom g) x hvf) (by rwa [hmax])

private theorem valFlatQuery_hsplit {I : Iface S T} {w : Nat} (hw : 0 < w)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (x : (I.dom g).denote) (y : (I.cod g).denote)
    (hvfY : ValFitsW w sEnc (I.cod g) y) (hflatY : ValFlat (I.cod g) y) :
    let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
    let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
      wordAnsCodec w I.dom I.cod tagEnc tagDec
    ∃ bs, DesValFlatIn w (I.cod g) bs y ∧
      packBits w (aEnc I g x y) = packBits w (qEnc I g x) ++ packBits w bs ∧
      (aEnc I g x y).length = (qEnc I g x).length + bs.length := by
  intro _ _; have hmax : max w 1 = w := Nat.max_eq_left hw
  let bs := @BitCodec.encode _ ((I.cod g).wordCodec w) y
  refine ⟨bs, ⟨rfl, hvfY, hflatY⟩, ?_, List.length_append⟩
  have heQ : qEnc I g x = (tagEnc g :: (I.dom g).wordEnc w x).flatMap (wordBits w) := by
    change wordBits (max w 1) (tagEnc g) ++ ((I.dom g).wordEnc (max w 1) x).flatMap (wordBits (max w 1)) = _
    rw [hmax, List.flatMap_cons]
  have hbs : bs = ((I.cod g).wordEnc w y).flatMap (wordBits w) := by
    change ((I.cod g).wordEnc (max w 1) y).flatMap (wordBits (max w 1)) = _; rw [hmax]
  change packBits w (qEnc I g x ++ bs) = _
  rw [heQ, hbs, ← List.flatMap_append, packBits_flatMap_mod hw, packBits_flatMap_mod hw,
    packBits_flatMap_mod hw, List.map_append]

@[expose] def valFlatQueryTagCodeTight (I : Iface S T) (w : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag)
    (guardC : Nat → List (RAMInstr numRegs)) (lG : Nat) (tG : Nat → Nat) (B_ans : Nat) :
    QueryTagCodeTight I g where
  serC := serWrapTagCode w (tagEnc g) (fun o' => serCode (I.dom g) o' [])
  guardC := guardC
  desC := desWrapCode w (fun o' => desCode (I.cod g) o' [] false)
  lS := serSz (I.dom g) [] + 11; lG := lG; lD := desSz (I.cod g) [] false + 7
  hS x := (1 + serLen w (I.dom g) x) * w; tS x := serTime w (I.dom g) x [] + 11
  L x := (1 + ((I.dom g).wordEnc (max w 1) x).length) * max w 1 + B_ans
  tG := tG; tD := desValFlatTDW w (I.cod g)

private theorem valFlatQueryTagOKTight {I : Iface S T} {w : Nat} {M : RAMMacros} {A : AnsPred I}
    (hw : 0 < w) (hS_law : DslBitCodecProofs.SigCodec.Lawful S)
    (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag) (g : I.Tag)
    (htagDec : tagDec (tagEnc g) = some g) (htagFit : Fits w (tagEnc g))
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g)) (hcodNo : (I.cod g).NoTbl)
    {guardC : Nat → List (RAMInstr numRegs)} {lG : Nat} {tG : Nat → Nat} {B_ans : Nat}
    (hlG : ∀ o, (guardC o).length = lG)
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      @AGuardTagOK _ _ _ I w M A (wordSigmaCodec w I.dom tagEnc tagDec)
        (wordAnsCodec w I.dom I.cod tagEnc tagDec) g p o lG regQ regC regT tG)
    (hmG : Monotone tG)
    (hA : ∀ x y, A g x y →
      (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length ≤ B_ans ∧
        ValFitsW w sEnc (I.cod g) y ∧ ValFlat (I.cod g) y) :
    @QueryTagOKTight S ι T I (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec) w M sEnc A g
      (valFlatQueryTagCodeTight I w tagEnc g guardC lG tG B_ans) := by
  let : BitCodec (Σ g : I.Tag, (I.dom g).denote) := wordSigmaCodec w I.dom tagEnc tagDec
  let : BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q) :=
    wordAnsCodec w I.dom I.cod tagEnc tagDec
  have hmax : max w 1 = w := Nat.max_eq_left hw
  let S0 := serFlat w hw (I.dom g) hdomFlat
  exact
    { hlS := fun o => serWrapTagCode_length (fun o' => serCode_length (I.dom g) o' []) o
      hlG, hlD := fun o => desWrapCode_length (fun o' => desCode_length (I.cod g) o' [] false) o
      ser_ok := ⟨SerKeep, SerWrapTagOut w (tagEnc g) S0, Or.inl rfl,
        fun p o hb hblk => SerI.toSerFHOK_tag_gen (spec := wireSpec I) hw htagFit S0 rfl M p o hb
          hblk (fun v => (1 + S0.words v) * w) (fun v => S0.time v + 11) (fun _ => le_rfl) (fun _ => le_rfl),
        valFlatQuery_hOut hw hS_law tagEnc tagDec g htagDec htagFit hdomFlat hdomNo⟩
      guard_ok := hG
      des_ok := ⟨DesKeep, DesValFlatIn w (I.cod g), Or.inl rfl,
        fun p o hb hblk => desValFlat_toDesFOK_gen (spec := wireSpec I) hw hcodNo M p o hb hblk
          (desValFlatTDW w (I.cod g)) (fun _ => le_rfl),
        fun x y hy => valFlatQuery_hsplit hw tagEnc tagDec g x y (hA x y hy).2.1 (hA x y hy).2.2⟩
      hS_le := fun x => by
        have hsl := serLen_eq_wordEnc_length hw (I.dom g) hdomNo hdomFlat x
        dsimp only [valFlatQueryTagCodeTight]; rw [hmax, hsl]; bound_solve
      q_le := fun x => by
        have hq := valFlatQuery_qLen (I := I) w tagEnc tagDec g x
        change (qEnc I g x).length = _ at hq; dsimp only [valFlatQueryTagCodeTight]; bound_solve
      len_le := fun x y hy => by
        have := (hA x y hy).1
        have : (aEnc I g x y).length = (qEnc I g x).length +
            (@BitCodec.encode _ ((I.cod g).wordCodec w) y).length := List.length_append
        have hq := valFlatQuery_qLen (I := I) w tagEnc tagDec g x
        change (qEnc I g x).length = _ at hq; dsimp only [valFlatQueryTagCodeTight]; bound_solve
      mono_tG := hmG
      mono_tD := fun _ _ hab => by
        have := Nat.div_le_div_right (c := w) hab
        dsimp only [valFlatQueryTagCodeTight, desValFlatTDW]; bound_solve }

@[expose] def pqQueryTagCodeT (I : Iface S T) (w B : Nat) (tagEnc : I.Tag → Nat) (g : I.Tag) :
    QueryTagCodeTight I g :=
  valFlatQueryTagCodeTight I w (capTag w tagEnc) g (pqLenGuardBlk B) 5 (fun _ => 4) B

theorem pqQueryTagOKTight_wire {I : Iface S T} {w B : Nat} {M : RAMMacros} (hw : 0 < w)
    (hS_law : DslBitCodecProofs.SigCodec.Lawful S) (tagEnc : I.Tag → Nat) (tagDec : Nat → Option I.Tag)
    (g : I.Tag) (hdec : tagDec (tagEnc g) = some g) (hsmall : tagEnc g ≤ wordCap w)
    (hdomFlat : tyFlat (I.dom g)) (hdomNo : NoNatTbl (I.dom g))
    (hcodFlat : tyFlat (I.cod g)) (hcodNo : NoNatTbl (I.cod g)) (hB : Fits w B) :
    @QueryTagOKTight S ι T I (wordSigmaCodec w I.dom tagEnc tagDec)
      (wordAnsCodec w I.dom I.cod tagEnc tagDec) w M sEnc (fsWordA w B I) g
      (pqQueryTagCodeT I w B tagEnc g) := by
  have he : pqQueryTagCodeT I w B tagEnc g =
      valFlatQueryTagCodeTight I w tagEnc g (pqLenGuardBlk B) 5 (fun _ => 4) B := by
    simp only [pqQueryTagCodeT, valFlatQueryTagCodeTight, capTag_of_le hsmall]
  rw [he]
  exact valFlatQueryTagOKTight (A := fsWordA w B I) hw hS_law tagEnc tagDec g hdec
    (lt_of_le_of_lt hsmall (wordCap_lt_two_pow w)) hdomFlat hdomNo hcodNo.noTbl
    (pqLenGuardBlk_length B) (fun _ _ hblk => pqLenGuardOK tagEnc tagDec hB hblk g)
    (fun _ _ _ => le_rfl) (fun x y hy => ⟨hy, fsWordA_valFits hw hB g hcodFlat hcodNo x y hy⟩)

end ValFlatTight

end Computational.Proofs.WordRAM.Compile.PqQueryTight
