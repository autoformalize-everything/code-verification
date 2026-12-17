/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # The `query` primitive for native (bit-concatenated) wire codecs (not trusted) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.QueryGN

open OracleComp OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros RAMProgram RAMCfg RAMInstr Fits packBits)
open Computational.Proofs.WordRAM.RamLib.Spec (BlockSpec BlockAt)
open Computational.Proofs.WordRAM.Compile.SpecG (WordsAt AGuardOK)
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface)
open Computational.Proofs.WordRAM.Compile.Interface (numRegs regHp regFp Slots wireSpec AnsPred)
open Computational.Proofs.WordRAM.Compile.Phase (regX regC regT)
open Computational.Proofs.WordRAM.Compile.Prims (exec execs SafeAll Safe storeSlot)
open Computational.Proofs.WordRAM.Compile.ExprCompile (Gen)
open Computational.Proofs.WordRAM.Compile.Codec (SerFOK DesFPost)
open Computational.Proofs.WordRAM.Compile.QueryG (regD regQ qSeg1 TailPre TailPost
  queryTail_gen queryPrimOK_gen exact_to_loose)

local macro "qEnc " I:term:arg g:term:arg x:term:arg : term =>
  `(BitCodec.encode (⟨$g, $x⟩ : Σ g : ($I).Tag, (($I).dom g).denote))

local macro "aEnc " I:term:arg g:term:arg x:term:arg a:term:arg : term =>
  `(BitCodec.encode (⟨⟨$g, $x⟩, $a⟩ : Σ q : (Σ g : ($I).Tag, (($I).dom g).denote), (wireSpec $I).Range q))

@[expose] def qSeg3N : List (RAMInstr numRegs) :=
  [.bin .sub regD regC regHp, .bin .add regHp regC regT, .copy regD regD, .bin .sub regT regT regQ]

@[expose] def codeQueryN (serC guardC desC : Nat → List (RAMInstr numRegs)) (lS lG : Nat) : Gen :=
  fun offs dst o =>
    qSeg1 (offs.headD 0) ++ serC (o + 4) ++ [.query regHp regQ regC regT] ++
      guardC (o + 4 + lS + 1) ++ qSeg3N ++ desC (o + 4 + lS + 1 + lG + 4) ++ storeSlot regX regD dst

theorem qSeg3N_length : qSeg3N.length = 4 := rfl

theorem codeQueryN_length {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
    (hS : ∀ o, (serC o).length = lS) (hG : ∀ o, (guardC o).length = lG)
    (hD : ∀ o, (desC o).length = lD) (offs : Slots) (dst o : Nat) :
    (codeQueryN serC guardC desC lS lG offs dst o).length = lS + lG + lD + 12 := by
  simp [codeQueryN, qSeg1, qSeg3N, hS, hG, hD]; bound_solve

theorem qSeg3N_exec (c : RAMCfg numRegs) :
    (execs qSeg3N c).data.regs regHp = c.data.regs regC + c.data.regs regT ∧
    (execs qSeg3N c).data.regs regC = c.data.regs regC ∧
    (execs qSeg3N c).data.regs regT = c.data.regs regT - c.data.regs regQ ∧
    (execs qSeg3N c).data.regs regQ = c.data.regs regQ ∧
    (execs qSeg3N c).data.regs regFp = c.data.regs regFp ∧
    (execs qSeg3N c).data.mem = c.data.mem := by
  simp [qSeg3N, exec, _root_.MainSecurity.RAMData.set, Function.update, regD, regC, regT, regQ,
    regHp, regFp, _root_.MainSecurity.RAMBinOp.eval]

theorem qSeg3N_safe {w : Nat} (c : RAMCfg numRegs) (h1 : c.data.regs regHp ≤ c.data.regs regC)
    (h2 : Fits w (c.data.regs regC + c.data.regs regT)) : SafeAll w qSeg3N c := by
  have hs := Phase.fits_mono (by bound_solve : c.data.regs regC - c.data.regs regHp ≤ _) h2
  have ht := Phase.fits_mono (by bound_solve : c.data.regs regT - c.data.regs regQ ≤ _) h2
  simp only [regC, regT, regQ, regHp] at hs ht h2
  simp [qSeg3N, SafeAll, Safe, exec, _root_.MainSecurity.RAMData.set, Function.update, regD, regC,
    regT, regQ, regHp, _root_.MainSecurity.RAMBinOp.eval, hs, ht, h2]

section Des

variable {S : Sig} {ι : Type} {spec : OracleSpec ι}
  [BitCodec spec.Domain] [BitCodec (Σ q : spec.Domain, spec.Range q)]

@[expose] def DesFPreN (w hb : Nat) (inp off inLen : Fin numRegs) (tD : Nat) (pre bs : List Bool)
    (c : RAMCfg numRegs) : Prop :=
  c.data.regs off = pre.length ∧ c.data.regs inLen = bs.length ∧
  WordsAt c.data.mem (c.data.regs inp) (packBits w (pre ++ bs)) ∧
  c.data.regs inp + (packBits w (pre ++ bs)).length ≤ c.data.regs regHp ∧
  0 < hb ∧ hb ≤ c.data.regs regHp ∧ Fits w (c.data.regs regHp + tD)

@[expose] def DesFOKN (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool)
    (p : RAMProgram numRegs) (o len hb : Nat) (inp off inLen dstR : Fin numRegs)
    (Keep : Fin numRegs → Prop) (t : Ty S) (tD : Nat → Nat)
    (In : List Bool → t.denote → Prop) : Prop :=
  ∀ pre bs v, In bs v → ∃ g : RAMCfg numRegs → RAMCfg numRegs,
    BlockSpec (spec := spec) w M p o len (DesFPreN w hb inp off inLen (tD bs.length) pre bs)
      (DesFPost w enc hb dstR Keep (tD bs.length) t v) (tD bs.length) (fun c => pure (some (g c)))

end Des

section Tail

variable {S : Sig} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]

theorem queryTailN {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool}
    {A : AnsPred I} {p : RAMProgram numRegs} {oG lG lD hb dst : Nat} {tG tD : Nat → Nat}
    (hw : 0 < w) (g : I.Tag) (x : (I.dom g).denote) (a : (I.cod g).denote) (hA : A g x a)
    (hG : AGuardOK w M A p oG lG regQ regC regT tG) (hS3 : BlockAt p (oG + lG) qSeg3N)
    {Keep : Fin numRegs → Prop} (hKfp : Keep regFp) {In : List Bool → (I.cod g).denote → Prop}
    (hD : DesFOKN (spec := wireSpec I) w M enc p (oG + (lG + 4)) lD hb regC regQ regT regX Keep
      (I.cod g) tD In)
    (hS4 : BlockAt p (oG + (lG + 4 + lD)) (storeSlot regX regD dst))
    (eP eQ bs : List Bool) (hIn : In bs a)
    (heP : eP = aEnc I g x a) (heQ : eQ = qEnc I g x) (hsplit : eP = eQ ++ bs) :
    ∃ gK : RAMCfg numRegs → RAMCfg numRegs,
      BlockSpec (spec := wireSpec I) w M p oG (lG + 4 + lD + 3)
        (TailPre w eP eQ hb dst (tD bs.length))
        (fun c c' => c' = gK c ∧ TailPost w enc (I.cod g) a eP hb dst (tD bs.length) c c')
        (tG eP.length + 4 + tD bs.length + 3) (fun c => pure (some (gK c))) := by
  have hlen : eP.length = eQ.length + bs.length := by rw [hsplit]; list_solve
  have hPk := DslWordCodecProofs.packBits_length_le hw eP
  obtain ⟨gG, hGB⟩ := hG g x a (spec := wireSpec I); rw [← heP, ← heQ] at hGB
  obtain ⟨gD, hDB⟩ := hD eQ bs a hIn
  refine queryTail_gen qSeg3N_length g x a hA hGB hS3
    (fun _ c1 ⟨⟨_, _, _⟩, _, _, _, _, _, hFit⟩ ⟨_, _, _, _, _, _⟩ =>
      qSeg3N_safe c1 (by bound_solve) (Phase.fits_mono (by bound_solve) hFit))
    (fun c => let h := qSeg3N_exec c; ⟨h.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
    hKfp hDB (fun c c1 ⟨⟨hTl, hW, _⟩, hQ0, _, hb0, _, _, hFit⟩ ⟨hm, _, _, hC, hT, hQ⟩ => by
      obtain ⟨hHp3, hC3, hT3, hQ3, -, hM3⟩ := qSeg3N_exec c1
      exact ⟨by rw [hQ3, hQ, hQ0], by rw [hT3, hT, hQ, hQ0, hTl]; bound_solve,
        by rw [hM3, hC3, hm, hC, ← hsplit]; exact hW,
        by rw [hC3, hHp3, hC, hT, hTl, ← hsplit]; bound_solve,
        hb0, by rw [hHp3, hC, hT]; bound_solve, by rw [hHp3, hC, hT, hTl]; exact hFit⟩) hS4

end Tail

open Computational.Proofs.WordRAM.Compile.CompGen (PrimOKC)

section Prim

variable {S : Sig} {O : Ops S} {ι₀ : Type} {T : OracleSpec ι₀} {I : Iface S T}
  [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
  [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
  {w : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
  (hw : 0 < w) (g : I.Tag) {serC guardC desC : Nat → List (RAMInstr numRegs)} {lS lG lD : Nat}
  (hlS : ∀ o, (serC o).length = lS) (hlG : ∀ o, (guardC o).length = lG)
  (hlD : ∀ o, (desC o).length = lD)

include hw hlS hlG hlD

open Classical in
theorem queryPrimOKN_loose_suf {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ x y, A g x y → (aEnc I g x y).length ≤ L x) (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) :=
  queryPrimOK_gen (O := O) hw g hlS hlG hlD qSeg3N_length
    (hS := tS) (tS := tS) (L := L) (tD_cap := fun x => tD (Lsuf x))
    (Qtime := fun x => 1 + tS x + L x + (tG (L x) + 4 + tD (Lsuf x) + 3))
    (Y := fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12)
    hKS2 hS hOut (fun p o hblk x y => hG p o hblk g x y)
    (fun p o hb dst x a hBG hB3 hBD hB4 ha _ => by
      obtain ⟨bs, hIn, hbs, hsp⟩ := hsplitN x a ha
      obtain ⟨gK, hK⟩ := queryTailN hw g x a ha (hG p _ hBG) hB3 hKD (hD p _ hb hBD) hB4 _ _ _ hIn rfl rfl hsp
      have := hmG (hL x a ha); have := hmD hbs
      exact ⟨gK, tD bs.length, this, hK.mono (fun _ h => h) (fun _ _ _ h => h) (by bound_solve)⟩)
    hL (fun _ => by bound_solve) (fun _ _ => by bound_solve)
    (fun x a hle ha => by
      have h1 := DslWordCodecProofs.packBits_length_le hw (aEnc I g x a)
      have h2 := hL x a ha; dsimp only [QueryG.qEnc, QueryG.aEnc] at hle ⊢; bound_solve)
    (fun _ _ => by bound_solve) (fun _ => by bound_solve)

open Classical in
theorem queryPrimOKN_loose {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x →
      ws.length = (packBits w (qEnc I g x)).length ∧ n = (qEnc I g x).length ∧
      ∃ rest, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote)
        ((ws.flatMap (_root_.MainSecurity.wordBits w)).take n) = some (⟨g, x⟩, rest))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ x y, A g x y → (aEnc I g x y).length ≤ L x) (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) :=
  queryPrimOKN_loose_suf hw g hlS hlG hlD hKS2 hKD hS hOut hG hD
    (fun x y hy => by
      obtain ⟨bs, hIn, hsp⟩ := hsplitN x y hy
      have h1 := congrArg List.length hsp; rw [List.length_append] at h1
      have := hL x y hy; exact ⟨bs, hIn, by bound_solve, hsp⟩) hL hmG hmD

theorem queryPrimOKN {tS L : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x → ws = packBits w (qEnc I g x) ∧ n = (qEnc I g x).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote) (qEnc I g x) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ x y, A g x y → (aEnc I g x y).length ≤ L x) (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (L x) + 12) :=
  queryPrimOKN_loose hw g hlS hlG hlD hKS2 hKD hS (exact_to_loose hw g hOut hdec) hG hD hsplitN hL hmG hmD

theorem queryPrimOKN_suf {tS L Lsuf : (I.dom g).denote → Nat} {tG tD : Nat → Nat}
    {KeepS KeepD : Fin numRegs → Prop} (hKS2 : KeepS regFp) (hKD : KeepD regFp)
    {OutS : Nat → List Nat → (I.dom g).denote → Prop}
    (hS : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (serC o) →
      SerFOK (spec := wireSpec I) w M enc p o lS hb regX regC regQ KeepS (I.dom g) tS OutS)
    (hOut : ∀ n ws x, OutS n ws x → ws = packBits w (qEnc I g x) ∧ n = (qEnc I g x).length)
    (hdec : ∀ x, BitCodec.decode (α := Σ g : I.Tag, (I.dom g).denote) (qEnc I g x) = some (⟨g, x⟩, []))
    (hG : ∀ (p : RAMProgram numRegs) (o : Nat), BlockAt p o (guardC o) →
      AGuardOK w M A p o lG regQ regC regT tG)
    {In : List Bool → (I.cod g).denote → Prop}
    (hD : ∀ (p : RAMProgram numRegs) (o hb : Nat), BlockAt p o (desC o) →
      DesFOKN (spec := wireSpec I) w M enc p o lD hb regC regQ regT regX KeepD (I.cod g) tD In)
    (hsplitN : ∀ x y, A g x y → ∃ bs, In bs y ∧ bs.length ≤ Lsuf x ∧ aEnc I g x y = qEnc I g x ++ bs)
    (hL : ∀ x y, A g x y → (aEnc I g x y).length ≤ L x) (hmG : Monotone tG) (hmD : Monotone tD) :
    PrimOKC (O := O) w M enc A (codeQueryN serC guardC desC lS lG) (lS + lG + lD + 12) 1
      (fun _ => Comp.query g (.var .zero))
      (fun x => 2 * tS x + L x + tG (L x) + tD (Lsuf x) + 12) :=
  queryPrimOKN_loose_suf hw g hlS hlG hlD hKS2 hKD hS (exact_to_loose hw g hOut hdec) hG hD hsplitN hL hmG hmD

end Prim

end Computational.Proofs.WordRAM.Compile.QueryGN
