/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqCanonSimHoles  -- proof-setup: allow-public-import

/-!
# Generalized Per-Tag `PrimOKCOn` & Non-Root `KeyInd` Tag Predicates (`KiSigDdhGenAns`)
-/

public section

set_option autoImplicit false

open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred regFp wireSpec)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.Phase (fits_mono)
open Computational.Proofs.WordRAM.Compile.PqQueryCodes (pqLenGuardBlk_length)
open Computational.Proofs.WordRAM.Form1.Pqxdh.CanonComp (CanonAuthPTag CanonAuthSigDdhTag
  CanonWidths PrimOKCOn canonAuthSigDdhQuery mapQueryComp)
open Computational.Proofs.WordRAM.Form1.Pqxdh.KeyIndKernelSim (keyIndNativeSigDdhAns)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqQuerySerG (auSigDdhCapG
  auSigDdh_nativeAnsAG_eq nativeQueryCodeG)
open Computational.Proofs.WordRAM.Form1.Pqxdh.WireIso (pqSigDdhToAuthC)
open Computational.Proofs.WordRAM.Native.DesSlope (ndesSlopeTD_mono)
open Computational.Proofs.WordRAM.Native.Layout (layEnc)
open Computational.Proofs.WordRAM.Native.PqAnsBridge (PqIfaceAnsBridge pqAuthSigDdhAnsBridge)
open Computational.Proofs.WordRAM.Native.PqQuerySer (PqIfaceQuerySer)
open Computational.Proofs.WordRAM.Native.SerI (serKeepN_regFp_regQ)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Comp Expr Iface Ops pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open SignalPqxdh.Costed (pqAuthSigAndDdhIface)

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns

open OracleSpec
open _root_.MainSecurity (BitCodec Fits RAMMacros)
open _root_.ReductionDsl (Comp Expr Iface Ops Ty pqAtomicOps pqAtomicSig pqSigAndDdhIface)
open _root_.SignalPqxdh.Costed (pqAuthSigAndDdhIface)

theorem primOKCOnG_of_iff {ιT ιW : Type} {T : OracleSpec ιT} {I : Iface pqAtomicSig T}
    {W : OracleSpec ιW} [BitCodec W.Domain] [BitCodec (Σ q : W.Domain, W.Range q)]
    {B : PqIfaceAnsBridge I W} {w : Nat} (Sr : PqIfaceQuerySer B w)
    {O : Ops pqAtomicSig} {capG : I.Tag → Nat} {M : RAMMacros} {A : AnsPred I}
    [BitCodec (Σ g : I.Tag, (I.dom g).denote)]
    [BitCodec (Σ q : (Σ g : I.Tag, (I.dom g).denote), (wireSpec I).Range q)]
    (hw : 0 < w) (g : I.Tag) (hcap : Fits w (capG g)) (Q : (I.dom g).denote → Prop)
    (hAg : ∀ x y, B.nativeAnsA (capG g) g x y ↔ A g x y)
    (hencQ : ∀ x, MainSecurity.BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote) =
      MainSecurity.BitCodec.encode (B.toQ g x))
    (hsplit : ∀ g' x y,
      MainSecurity.BitCodec.encode
          (⟨⟨g', x⟩, y⟩ : Σ q : (Σ g' : I.Tag, (I.dom g').denote), (wireSpec I).Range q) =
        MainSecurity.BitCodec.encode (⟨g', x⟩ : Σ g' : I.Tag, (I.dom g').denote) ++
          layEnc sEnc (B.codLay g') y)
    (hdec : ∀ x, Q x → MainSecurity.BitCodec.decode (α := Σ g' : I.Tag, (I.dom g').denote)
      (MainSecurity.BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)) = some (⟨g, x⟩, [])) :
    PrimOKCOn (O := O) Q w M sEnc A ((nativeQueryCodeG Sr hw capG).gQ g)
      ((nativeQueryCodeG Sr hw capG).lQ g) ((nativeQueryCodeG Sr hw capG).rQ g)
      (fun _ => ReductionDsl.Comp.query g (.var .zero)) ((nativeQueryCodeG Sr hw capG).XQ g) :=
  (PqQuerySerG.queryPrimOKN_on_tag (O := O) (A := A) (A_g := B.nativeAnsA (capG g))
    (L := fun x => (MainSecurity.BitCodec.encode (⟨g, x⟩ : Σ g' : I.Tag, (I.dom g').denote)).length + capG g)
    (Lsuf := fun _ => capG g) (KeepD := (· = regFp))
    (In := fun bs v => bs = layEnc sEnc (B.codLay g) v ∧ Fits w bs.length)
    hw g Q hAg (Sr.serCode_length g) (pqLenGuardBlk_length (capG g))
    (B.desCode_length w hw g) serKeepN_regFp_regQ rfl (Sr.serFOK hw g M)
    (fun _ _ x h => (hencQ x).symm ▸ h) hdec (fun _ _ hblk => B.lenGuard_aGuardOK hsplit hcap hblk)
    (B.desFOKN_of_fits hw g M)
    (fun x y hy => ⟨layEnc sEnc (B.codLay g) y,
      ⟨rfl, fits_mono ((hAg x y).mpr hy) hcap⟩, (hAg x y).mpr hy, hsplit g x y⟩)
    (fun x y hy => by
      rw [hsplit g x y, List.length_append]
      exact Nat.add_le_add_left ((hAg x y).mpr hy) _)
    (fun _ _ _ => le_rfl) (ndesSlopeTD_mono (B.codLay g) w)).mono_time fun x => by
    dsimp only [nativeQueryCodeG, Computational.Proofs.WordRAM.Native.PqQuerySer.PqIfaceQuerySer.nativeQueryCode]
    rw [hencQ x]

@[expose] def NonRootSigDdhTag : pqAuthSigAndDdhIface.Tag → Prop
  | .inl (.inl _) | .inr _ => True
  | .inl (.inr _) => False

@[expose] def KiSigDdhTag (W : CanonWidths) (g : pqAuthSigAndDdhIface.Tag) : Prop :=
  CanonAuthSigDdhTag W g ∧ NonRootSigDdhTag g

theorem pqSigDdhToAuthC_queriesIn_nonRoot {O : Ops pqAtomicSig} :
    ∀ {Γ t} (c : Comp O pqSigAndDdhIface Γ t), QueriesIn NonRootSigDdhTag (pqSigDdhToAuthC c)
  | _, _, .ret _ | _, _, .sample _ _ => trivial
  | _, _, .query g _ => by rcases g with _ | (_ | ⟨⟩) <;> trivial
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
    ⟨pqSigDdhToAuthC_queriesIn_nonRoot c, pqSigDdhToAuthC_queriesIn_nonRoot k⟩
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b
  | _, _, .mapM _ _ b | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b =>
    pqSigDdhToAuthC_queriesIn_nonRoot b

theorem mapQueryComp_queriesIn_of {ι : Type} {T : OracleSpec ι} {I : Iface pqAtomicSig T}
    (fQ : ∀ {Γ} (g : I.Tag), Expr pqAtomicOps Γ (I.dom g) → Comp pqAtomicOps I Γ (I.cod g))
    {U V : I.Tag → Prop}
    (hfQ : ∀ {Γ} (g : I.Tag) (e : Expr pqAtomicOps Γ (I.dom g)), U g → QueriesIn V (fQ g e)) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t), QueriesIn U c → QueriesIn V (mapQueryComp @fQ c)
  | _, _, .ret _, _ | _, _, .sample _ _, _ => trivial
  | _, _, .query g e, h => hfQ g e h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h | _, _, .caseSum _ c k, h =>
    ⟨mapQueryComp_queriesIn_of fQ hfQ c h.1, mapQueryComp_queriesIn_of fQ hfQ k h.2⟩
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h
  | _, _, .mapM _ _ b, h | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h =>
    mapQueryComp_queriesIn_of fQ hfQ b h

theorem canonAuthSigDdhQuery_queriesIn_ki (W : CanonWidths) {Γ} :
    (g : pqAuthSigAndDdhIface.Tag) → (e : Expr pqAtomicOps Γ (pqAuthSigAndDdhIface.dom g)) →
    (hg : NonRootSigDdhTag g) → QueriesIn (KiSigDdhTag W) (canonAuthSigDdhQuery W g e)
  | .inl (.inl t), _, _ => by cases t <;> exact ⟨by simp [CanonAuthSigDdhTag, CanonAuthPTag], trivial⟩
  | .inl (.inr _), _, hg => hg.elim
  | .inr (.inl _), _, _ => ⟨rfl, trivial⟩
  | .inr (.inr ()), _, _ => ⟨trivial, trivial⟩

theorem keyIndNativeSigDdhAns_iff_capG {m : Nat} (h8 : 8 ≤ 4 * m) (g : pqAuthSigAndDdhIface.Tag)
    (hg : NonRootSigDdhTag g) (x : (pqAuthSigAndDdhIface.dom g).denote)
    (y : (pqAuthSigAndDdhIface.cod g).denote) :
    pqAuthSigDdhAnsBridge.nativeAnsA (auSigDdhCapG m g) g x y ↔
      keyIndNativeSigDdhAns (4 * m) g x y := by
  have h := congrFun (congrFun (congrFun (auSigDdh_nativeAnsAG_eq h8) g) x) y
  rcases g with (_ | _) | (_ | ⟨⟩) <;> first | exact hg.elim | exact Iff.of_eq h

end Computational.Proofs.WordRAM.Form1.Pqxdh.KiSigDdhGenAns
