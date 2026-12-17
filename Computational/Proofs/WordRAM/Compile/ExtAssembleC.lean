/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.ExprCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompile  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeComp  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeCompHoles  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CodeSizeReq  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompGen
public import Computational.Proofs.WordRAM.Compile.CompIter  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompLoops  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompFoldM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompMapM  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.CompConsumeFirst  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.QueryG  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Codec  -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.SpecG  -- proof-setup: allow-public-import
import ProofLib.Solvers
meta import ProofLib.Solvers

/-! # Computation-side `ExtCodeC` / `ExtOKC` and code-size assembly (`ExtAssembleC`, untrusted). -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.ExtAssembleC

open OracleSpec
open _root_.MainSecurity (BitCodec RAMMacros)
open _root_.ReductionDsl (Sig Ty Env Ops Expr Comp Iface bits)
open Interface (wireSpec AnsPred)
open CodeSize (compNodes)
open ExprCompile (Gen GenOK ExtCode loopX)
open CompCompile (GenOKC ExtCodeC compReq)
open CodeSizeCompile (GenW)
open CodeSizeComp (ExtWC ExtLC)
open CodeSizeReq (ExtR ExtRC compReq_le_nodes)
open CodeSizeCompHoles (PrimW CompListHoles CompListW CompListL CompListR
  mkExtCodeC mkExtCodeC_extWC mkExtCodeC_extLC mkExtCodeC_extRC)
open CompGen (SampOK QueryOK)
open CompLoops (codeFindM codeAnyM genW_findM genW_anyM)
open CompFoldM (codeFoldM foldMLen foldMReq genW_foldM)
open CompMapM (codeMapM mapMLen mapMReq genC_mapM genW_mapM extLC_mapM extRC_mapM)
open CompConsumeFirst (codeConsumeFirstM consumeFirstMLen consumeFirstMReq consumeFirstMLen_le
  genC_consumeFirstM genW_consumeFirstM)

@[expose] def wTop : Nat := 192
@[expose] def RAMWordWindow' (w : Nat) : Prop := 35 ≤ w ∧ w ≤ wTop

@[expose] def findMLen (_K ll lp : Nat) : Nat := ll + lp + 47
@[expose] def findMReq (_K rl rp : Nat) : Nat := max 6 (max (rl + 1) (rp + 5))
@[expose] def anyMLen (_K ll lp : Nat) : Nat := ll + lp + 47
@[expose] def anyMReq (_K rl rp : Nat) : Nat := max 6 (max (rl + 1) (rp + 5))

structure CompMapCfmCode where
  mapM : Nat → Gen → Nat → Gen → Nat → Gen
  mapMLen : Nat → Nat → Nat → Nat
  mapMReq : Nat → Nat → Nat → Nat
  consumeFirstM : Nat → Gen → Nat → Gen → Nat → Gen → Nat → Gen
  consumeFirstMLen : Nat → Nat → Nat → Nat → Nat
  consumeFirstMReq : Nat → Nat → Nat → Nat → Nat

structure CompMapCfmOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (mc : CompMapCfmCode) : Prop where
  mapM_ok : ∀ {Γ : List (Ty S)} {t u : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (f : Comp O I (t :: Γ) u) (gl : Gen) (ll rl : Nat) (Xl : Env Γ → Nat) (gf : Gen)
    (lf rf : Nat) (Xf : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gf lf rf Xf f →
    GenOKC w M enc A B (mc.mapM K gl ll gf lf) (mc.mapMLen K ll lf) (mc.mapMReq K rl rf)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xf (.cons x ρ))) (Comp.mapM K l f)
  consumeFirstM_ok : ∀ {Γ : List (Ty S)} {t : Ty S} (K : Nat) (l : Expr O Γ (.list t))
    (p : Comp O I (t :: Γ) .bool) (mk : Expr O (t :: Γ) t) (gl : Gen) (ll rl : Nat)
    (Xl : Env Γ → Nat) (gp : Gen) (lp rp : Nat) (Xp : Env (t :: Γ) → Nat) (gm : Gen)
    (lm rm : Nat) (Xm : Env (t :: Γ) → Nat),
    GenOK w M enc B gl ll rl Xl l → GenOKC w M enc A B gp lp rp Xp p →
    GenOK w M enc B gm lm rm Xm mk →
    GenOKC w M enc A B (mc.consumeFirstM K gl ll gp lp gm lm) (mc.consumeFirstMLen K ll lp lm)
      (mc.consumeFirstMReq K rl rp rm)
      (fun ρ => Xl ρ + loopX K (l.eval ρ) (fun x => Xp (.cons x ρ) + Xm (.cons x ρ)))
      (Comp.consumeFirstM K l p mk)

structure CompMapCfmW (N : Nat) (mc : CompMapCfmCode) : Prop where
  mapM : ∀ K ga la ra La gb lb rb Lb, GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N (mc.mapM K ga la gb lb) (mc.mapMLen K la lb) (mc.mapMReq K ra rb) (2 * bits K + 2 + La + Lb)
  consumeFirstM : ∀ K ga la ra La gb lb rb Lb gc lc rc Lc, GenW N ga la ra La → GenW N gb lb rb Lb →
    GenW N gc lc rc Lc →
    GenW N (mc.consumeFirstM K ga la gb lb gc lc) (mc.consumeFirstMLen K la lb lc)
      (mc.consumeFirstMReq K ra rb rc) (2 * bits K + 2 + La + Lb + Lc)

structure CompMapCfmL (C : Nat) (mc : CompMapCfmCode) : Prop where
  mapM : ∀ K la lb, mc.mapMLen K la lb ≤ la + lb + C
  consumeFirstM : ∀ K la lb lc, mc.consumeFirstMLen K la lb lc ≤ la + lb + lc + C

structure CompMapCfmR (C : Nat) (mc : CompMapCfmCode) : Prop where
  mapM : ∀ K ra rb, mc.mapMReq K ra rb ≤ ra + rb + C
  consumeFirstM : ∀ K ra rb rc, mc.consumeFirstMReq K ra rb rc ≤ ra + rb + rc + C

@[expose] def mkCompListHoles {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (mc : CompMapCfmCode) : CompListHoles O I where
  findM := codeFindM; findMLen := findMLen; findMReq := findMReq
  anyM := codeAnyM; anyMLen := anyMLen; anyMReq := anyMReq
  mapM := mc.mapM; mapMLen := mc.mapMLen; mapMReq := mc.mapMReq
  consumeFirstM := mc.consumeFirstM; consumeFirstMLen := mc.consumeFirstMLen
  consumeFirstMReq := mc.consumeFirstMReq
  foldM := codeFoldM; foldMLen := foldMLen; foldMReq := foldMReq

private theorem mkCompListW {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {N : Nat} (hN : 15 ≤ N) (mc : CompMapCfmCode) (hmc : CompMapCfmW N mc) :
    CompListW N (mkCompListHoles (O := O) (I := I) mc) :=
  ⟨genW_findM hN, genW_anyM hN, hmc.mapM, hmc.consumeFirstM, genW_foldM hN⟩

private theorem mkCompListL {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {C : Nat} (hC : 47 ≤ C) (mc : CompMapCfmCode) (hmc : CompMapCfmL C mc) :
    CompListL C (mkCompListHoles (O := O) (I := I) mc) :=
  ⟨fun _ _ _ => by simp only [mkCompListHoles, findMLen]; bound_solve,
   fun _ _ _ => by simp only [mkCompListHoles, anyMLen]; bound_solve,
   hmc.mapM, hmc.consumeFirstM,
   fun _ _ _ _ => by simp only [mkCompListHoles, foldMLen]; bound_solve⟩

private theorem mkCompListR {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {C : Nat} (hC : 6 ≤ C) (mc : CompMapCfmCode) (hmc : CompMapCfmR C mc) :
    CompListR C (mkCompListHoles (O := O) (I := I) mc) :=
  ⟨fun _ _ _ => by simp only [mkCompListHoles, findMReq]; bound_solve,
   fun _ _ _ => by simp only [mkCompListHoles, anyMReq]; bound_solve,
   hmc.mapM, hmc.consumeFirstM,
   fun _ _ _ _ => by simp only [mkCompListHoles, foldMReq]; bound_solve⟩

structure SampCode {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) where
  gS : I.smp.Samp → Gen
  lS : I.smp.Samp → Nat
  rS : I.smp.Samp → Nat
  XS : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat

@[expose] def SampCodeOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (sc : SampCode I) : Prop :=
  SampOK (O := O) w M enc A B sc.gS sc.lS sc.rS sc.XS

structure SampW {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (N : Nat) (sc : SampCode I) : Prop where
  primW : ∀ s, PrimW N (sc.gS s) (sc.lS s) (sc.rS s)

structure SampL {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (sc : SampCode I) : Prop where
  len_le : ∀ s, sc.lS s + 6 ≤ C

structure SampR {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (sc : SampCode I) : Prop where
  req_le : ∀ s, sc.rS s + 2 ≤ C

structure QueryCode {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) where
  gQ : I.Tag → Gen
  lQ : I.Tag → Nat
  rQ : I.Tag → Nat
  XQ : (g : I.Tag) → (I.dom g).denote → Nat

@[expose] def QueryCodeOK {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (w : Nat) (M : RAMMacros) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (B : Nat) (qc : QueryCode I) : Prop :=
  QueryOK (O := O) w M enc A B qc.gQ qc.lQ qc.rQ qc.XQ

structure QueryW {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (N : Nat) (qc : QueryCode I) : Prop where
  primW : ∀ g, PrimW N (qc.gQ g) (qc.lQ g) (qc.rQ g)

structure QueryL {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (qc : QueryCode I) : Prop where
  len_le : ∀ g, qc.lQ g + 6 ≤ C

structure QueryR {S : Sig} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (C : Nat) (qc : QueryCode I) : Prop where
  req_le : ∀ g, qc.rQ g + 2 ≤ C

section Assemble

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def asmExtCodeC (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode) : ExtCodeC O I :=
  mkExtCodeC sc.gS sc.lS sc.rS sc.XS qc.gQ qc.lQ qc.rQ qc.XQ (mkCompListHoles mc)

theorem asmExtWC {N : Nat} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hN : 15 ≤ N) (hsc : SampW N sc) (hqc : QueryW N qc) (hmc : CompMapCfmW N mc) :
    ExtWC N (asmExtCodeC (O := O) sc qc mc) :=
  mkExtCodeC_extWC hN hsc.primW hqc.primW (mkCompListW hN mc hmc)

theorem asmExtLC {C : Nat} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hC : 47 ≤ C) (hsc : SampL C sc) (hqc : QueryL C qc) (hmc : CompMapCfmL C mc) :
    ExtLC C (asmExtCodeC (O := O) sc qc mc) :=
  mkExtCodeC_extLC (by bound_solve) hsc.len_le hqc.len_le (mkCompListL hC mc hmc)

theorem asmExtRC {C : Nat} (sc : SampCode I) (qc : QueryCode I) (mc : CompMapCfmCode)
    (hC : 6 ≤ C) (hsc : SampR C sc) (hqc : QueryR C qc) (hmc : CompMapCfmR C mc) :
    ExtRC C (asmExtCodeC (O := O) sc qc mc) :=
  mkExtCodeC_extRC (by bound_solve) hsc.req_le hqc.req_le (mkCompListR hC mc hmc)

@[expose] def concreteCompMapCfmCode : CompMapCfmCode where
  mapM := codeMapM; mapMLen := mapMLen; mapMReq := mapMReq
  consumeFirstM := codeConsumeFirstM; consumeFirstMLen := consumeFirstMLen
  consumeFirstMReq := consumeFirstMReq

theorem concreteCompMapCfmCode_ok [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    {w B : Nat} {M : RAMMacros} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I}
    (hB : 35 ≤ B) : CompMapCfmOK (O := O) w M enc A B concreteCompMapCfmCode where
  mapM_ok K l f _ _ _ _ _ _ _ _ hl hf := genC_mapM K l f hl hf hB
  consumeFirstM_ok K l p mk _ _ _ _ _ _ _ _ _ _ _ _ hl hp hm := genC_consumeFirstM K l p mk hl hp hm hB

theorem concreteCompMapCfmCode_W {N : Nat} (hN : 15 ≤ N) :
    CompMapCfmW N concreteCompMapCfmCode := ⟨genW_mapM hN, genW_consumeFirstM hN⟩

theorem concreteCompMapCfmCode_L {C : Nat} (hC : 104 ≤ C) :
    CompMapCfmL C concreteCompMapCfmCode := ⟨extLC_mapM (by bound_solve), consumeFirstMLen_le hC⟩

theorem concreteCompMapCfmCode_R {C : Nat} (hC : 7 ≤ C) :
    CompMapCfmR C concreteCompMapCfmCode :=
  ⟨extRC_mapM (by bound_solve), fun _ _ _ _ => by simp only [concreteCompMapCfmCode, consumeFirstMReq]; bound_solve⟩

@[expose] def concreteExtCodeC (sc : SampCode I) (qc : QueryCode I) : ExtCodeC O I :=
  asmExtCodeC sc qc concreteCompMapCfmCode

theorem concreteExtCodeC_extWC {N : Nat} (sc : SampCode I) (qc : QueryCode I)
    (hN : 15 ≤ N) (hsc : SampW N sc) (hqc : QueryW N qc) :
    ExtWC N (concreteExtCodeC (O := O) sc qc) :=
  asmExtWC sc qc concreteCompMapCfmCode hN hsc hqc (concreteCompMapCfmCode_W hN)

theorem concreteExtCodeC_extLC {C : Nat} (sc : SampCode I) (qc : QueryCode I)
    (hC : 104 ≤ C) (hsc : SampL C sc) (hqc : QueryL C qc) :
    ExtLC C (concreteExtCodeC (O := O) sc qc) :=
  asmExtLC sc qc concreteCompMapCfmCode (by bound_solve) hsc hqc (concreteCompMapCfmCode_L hC)

theorem concreteExtCodeC_extRC {C : Nat} (sc : SampCode I) (qc : QueryCode I)
    (hC : 7 ≤ C) (hsc : SampR C sc) (hqc : QueryR C qc) :
    ExtRC C (concreteExtCodeC (O := O) sc qc) :=
  asmExtRC sc qc concreteCompMapCfmCode (by bound_solve) hsc hqc (concreteCompMapCfmCode_R hC)

theorem compReq_concreteExtCodeC_le_nodes {C : Nat} (E : ExtCode O) (sc : SampCode I)
    (qc : QueryCode I) (hC : 7 ≤ C) (hER : ExtR C E) (hsc : SampR C sc) (hqc : QueryR C qc)
    {Γ : List (Ty S)} {t : Ty S} (cm : Comp O I Γ t) :
    compReq E (concreteExtCodeC sc qc) cm ≤ C * compNodes cm :=
  compReq_le_nodes E (concreteExtCodeC sc qc) (by bound_solve) hER
    (concreteExtCodeC_extRC sc qc hC hsc hqc) cm

end Assemble

end Computational.Proofs.WordRAM.Compile.ExtAssembleC
